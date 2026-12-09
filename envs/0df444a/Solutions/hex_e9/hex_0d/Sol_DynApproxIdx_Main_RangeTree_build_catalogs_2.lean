-- Prove2me | solution 2 for DynApproxIdx.Main.RangeTree.build_catalogs
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:12:23.208874+00:00
-- url     : https://prove2.me/submissions/54f644ca-68d2-4dfb-9781-cba49194748d

import Definitions.hex_68.hex_f4.Def_DynApproxIdx_Main_RadixRangeTree
import Theorems.hex_9f.hex_4f.Thm_DynApproxIdx_Main_RangeTree_RAM_read_point_arrays
import Theorems.hex_87.hex_13.Thm_DynApproxIdx_Main_RangeTree_RAM_sort_identifiers_by_x
import Theorems.hex_65.hex_40.Thm_DynApproxIdx_Main_RangeTree_RAM_radix_bucket_correct
import Theorems.hex_e6.hex_6c.Thm_DynApproxIdx_Main_RangeTree_RAM_prepare_compressed_y_order
import Theorems.hex_ee.hex_6f.Thm_DynApproxIdx_Main_RangeTree_RAM_scatter_catalogs_by_node


namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

@[simp] theorem length_code (b : Block) (pc : ℕ) : (b.code pc).length = b.size := by
  induction b generalizing pc <;> simp [Block.code, Block.size, *] <;> omega

theorem At.left {P x y : Program} {pc} (h : At P pc (x ++ y)) : At P pc x := by
  intro i hi
  rw [h i (by simp; omega), List.getElem?_append_left hi]

theorem At.right {P x y : Program} {pc} (h : At P pc (x ++ y)) : At P (pc+x.length) y := by
  intro i hi
  rw [Nat.add_assoc, h (x.length+i) (by simp [hi]), List.getElem?_append_right (by omega)]
  simp

theorem At.head {P : Program} {pc op rest} (h : At P pc (op :: rest)) : P[pc]? = some op := by
  simpa using h 0 (by simp)

theorem At.tail {P : Program} {pc op rest} (h : At P pc (op :: rest)) : At P (pc+1) rest := by
  exact At.right (x := [op]) h

private theorem branch_parts {P : Program} {r pc} {x y : Block}
    (h : At P pc ((Block.branch r x y).code pc)) :
    P[pc]? = some (.bltz r (pc+2+y.size)) ∧ At P (pc+1) (y.code (pc+1)) ∧
    P[pc+1+y.size]? = some (.jmp (pc+(2+x.size+y.size))) ∧
    At P (pc+2+y.size) (x.code (pc+2+y.size)) := by
  simp only [Block.code, List.append_assoc, List.singleton_append] at h
  have tail := h.tail
  have after := tail.right
  simp only [length_code] at after
  refine ⟨h.head, tail.left, after.head, ?_⟩
  convert after.tail using 1; omega

private theorem loop_parts {P : Program} {r pc} {x : Block}
    (h : At P pc ((Block.loop r x).code pc)) :
    P[pc]? = some (.bltz r (pc+2)) ∧ P[pc+1]? = some (.jmp (pc+(3+x.size))) ∧
    At P (pc+2) (x.code (pc+2)) ∧ P[pc+2+x.size]? = some (.jmp pc) := by
  simp only [Block.code, List.cons_append, List.nil_append] at h
  have tail := h.tail.tail
  refine ⟨h.head, h.tail.head, tail.left, ?_⟩
  simpa using tail.right.head

theorem run_add {w} (P : Program) (ω : ℕ → BitVec w) (st : Config w) (t u : ℕ) :
    run P ω st (t+u) = run P ω (run P ω st t) u := by
  rw [Nat.add_comm t u, run, Function.iterate_add_apply]
  rfl

private theorem prim_sound {P : Program} {w} (ω : ℕ → BitVec w) (st : Config w) (op : Prim)
    {t : State w} (hp : P[st.pc]? = some op.instr) (he : op.eval (view st) = some t) :
    (step P ω st).pc = st.pc+1 ∧ view (step P ω st) = t := by
  cases op <;> simp only [Prim.instr] at hp <;> simp only [step, hp, BitVec.or_self]
  all_goals first
    | exact ⟨rfl, Option.some.inj he⟩
    | exact ⟨rfl, (Option.some.inj (show some _ = some t from he))⟩
    | cases hi : st.input <;> simp [Prim.eval, view, hi] at he ⊢ <;> first | exact he | (subst t; exact ⟨rfl, rfl⟩)

private theorem jump_step {P : Program} {w} {ω : ℕ → BitVec w} {st : Config w} {dest}
    (h : P[st.pc]? = some (.jmp dest)) : step P ω st = {st with pc := dest} := by
  rw [step, h]

theorem Exec.sound {w} {b : Block} {s t : State w} {n} (h : Exec b s n t) :
    ∀ (P : Program) (ω : ℕ → BitVec w) (pc : ℕ) (st : Config w),
      At P pc (b.code pc) → st.pc = pc → view st = s →
      (run P ω st n).pc = pc+b.size ∧ view (run P ω st n) = t := by
  induction h with
  | skip => intro P ω pc st ha hpc hv; exact ⟨hpc,hv⟩
  | @prim op s t ok =>
    intro P ω pc st ha hpc hv
    have := prim_sound ω st op (hpc ▸ ha.head) (hv ▸ ok)
    simpa [run, hpc, Block.size] using this
  | @seq x y s u t m n left right ihx ihy =>
    intro P ω pc st ha hpc hv
    obtain ⟨px, vx⟩ := ihx P ω pc st ha.left hpc hv
    have py := ihy P ω (pc+x.size) _ (by simpa using ha.right) px vx
    simpa only [run_add, Block.size, Nat.add_assoc] using py
  | @yes r x y s t n test next ih =>
    intro P ω pc st ha hpc hv
    obtain ⟨head, _, _, hx⟩ := branch_parts ha
    have ht : (st.mem r).msb = true := by simpa [← hv, view] using test
    have hs : step P ω st = {st with pc := pc+2+y.size} := by simp [step, hpc, head, ht]
    have hn := ih P ω _ (step P ω st) hx (by simp [hs]) (by simpa [hs, view] using hv)
    rw [run_add]
    change (run P ω (step P ω st) n).pc = _ ∧ _
    exact ⟨hn.1.trans (by simp [Block.size]; omega), hn.2⟩
  | @no r x y s t n test next ih =>
    intro P ω pc st ha hpc hv
    obtain ⟨head, hy, ret, _⟩ := branch_parts ha
    have ht : (st.mem r).msb = false := by simpa [← hv, view] using test
    have hs : step P ω st = {st with pc := pc+1} := by simp [step, hpc, head, ht]
    obtain ⟨pn,vn⟩ := ih P ω _ (step P ω st) hy (by simp [hs]) (by simpa [hs, view] using hv)
    rw [run_add, run_add]
    change (step P ω (run P ω (step P ω st) n)).pc = _ ∧ view (step P ω (run P ω (step P ω st) n)) = _
    rw [jump_step (pn ▸ ret)]
    exact ⟨rfl, vn⟩
  | @stop r x s test =>
    intro P ω pc st ha hpc hv
    obtain ⟨head, jump, _, _⟩ := loop_parts ha
    have ht : (st.mem r).msb = false := by simpa [← hv, view] using test
    change (step P ω (step P ω st)).pc = _ ∧ view (step P ω (step P ω st)) = _
    have hs : step P ω st = {st with pc := pc+1} := by simp [step, hpc, head, ht]
    rw [hs, jump_step jump]
    exact ⟨rfl, hv⟩
  | @more r x s u t m n test body rest ihb ihr =>
    intro P ω pc st ha hpc hv
    obtain ⟨head, _, hx, ret⟩ := loop_parts ha
    have ht : (st.mem r).msb = true := by simpa [← hv, view] using test
    have hs : step P ω st = {st with pc := pc+2} := by simp [step, hpc, head, ht]
    obtain ⟨pn,vn⟩ := ihb P ω _ (step P ω st) hx (by simp [hs]) (by simpa [hs, view] using hv)
    let mid := run P ω (step P ω st) m
    have hj : step P ω mid = {mid with pc := pc} := jump_step (pn ▸ ret)
    have next := ihr P ω pc (step P ω mid) ha (by simp [hj]) (by simpa [hj, view] using vn)
    rw [run_add, run_add, run_add]
    exact next

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM

/-- Deterministic execution of loop-free code; loops are handled by induction on their runs. -/
def straight {w : ℕ} : Block → State w → Option (State w)
  | .skip, s => some s
  | .prim p, s => p.eval s
  | .seq x y, s => (straight x s).bind (straight y)
  | .branch r x y, s => if (s.mem r).msb then straight x s else straight y s
  | .loop _ _, _ => none

theorem straight_exec {w} {b : Block} {s t : State w} (h : straight b s = some t) :
    ∃ n ≤ b.size, Exec b s n t := by
  induction b generalizing s t with
  | skip => cases h; exact ⟨0, le_rfl, .skip _⟩
  | prim op => exact ⟨1, le_rfl, .prim h⟩
  | seq a b ia ib =>
    change (straight a s).bind _ = some t at h
    obtain ⟨u, hu, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m, hm, he⟩ := ia hu
    obtain ⟨n, hn, hf⟩ := ib ht
    exact ⟨m+n, Nat.add_le_add hm hn, .seq he hf⟩
  | branch r x y ix iy =>
    cases ht : (s.mem r).msb with
    | true =>
      obtain ⟨n,hn,he⟩ := ix (by simpa [straight, ht] using h)
      exact ⟨1+n, by simp [Block.size]; omega, .yes ht he⟩
    | false =>
      obtain ⟨n,hn,he⟩ := iy (by simpa [straight, ht] using h)
      exact ⟨1+n+1, by simp [Block.size]; omega, .no ht he⟩
  | loop => cases h

structure Frame {w : ℕ} (r : ℕ) (s t : State w) : Prop where
  mem : ∀ i, Outside r i → t.mem i = s.mem i
  input : t.input = s.input
  output : t.output = s.output

theorem Frame.refl {w} (r) (s : State w) : Frame r s s := ⟨fun _ _ => rfl, rfl, rfl⟩
theorem Frame.trans {w r} {s u t : State w} (h : Frame r s u) (j : Frame r u t) : Frame r s t :=
  ⟨fun i hi => (j.mem i hi).trans (h.mem i hi), j.input.trans h.input, j.output.trans h.output⟩
theorem Frame.lower {w r r'} {s t : State w} (h : Frame r s t) (le : r' ≤ r) : Frame r' s t :=
  ⟨fun i hi => h.mem i (hi.imp (fun h => h.trans_le le) id), h.input, h.output⟩

@[simp] theorem put_here {w} (s : State w) (r) (x : BitVec w) : (put s r x).mem r = x := by simp [put]
theorem put_away {w} (s : State w) (r i) (x : BitVec w) (h : i ≠ r) : (put s r x).mem i = s.mem i := by
  simp [put, Function.update_of_ne h]

theorem framePut {w} (s : State w) {r i} (v : BitVec w) (h₁ : r ≤ i) (h₂ : i < 128) :
    Frame r s (put s i v) :=
  ⟨fun j hj => put_away _ _ _ _ (by rcases hj with hj | hj <;> omega), rfl, rfl⟩

/-- Expressions only use registers from r through r + need - 1. -/
def Expr.need : Expr → ℕ
  | .lit _ => 2
  | .reg _ => 1
  | .load e => e.need
  | .bin _ a b => max 3 (max a.need (b.need+1))

theorem Expr.need_pos (e : Expr) : 0 < e.need := by
  induction e <;> simp [Expr.need, *]

def Agrees {w} (s : State w) (m : ℕ → ℕ) := ∀ i, Outside 64 i → (s.mem i).toNat = m i

theorem Frame.agrees {w r} {s t : State w} (f : Frame r s t) (hr : 64 ≤ r) {m} (h : Agrees s m) :
    Agrees t m := fun i hi => (congrArg BitVec.toNat ((f.lower hr).mem i hi)).trans (h i hi)

def Op.valid (w x y : ℕ) : Op → Prop
  | .sub => 2*x < 2^w ∧ 2*y < 2^w
  | .pair => 2*x < 2^w ∧ 2*y < 2^w ∧ Nat.pair x y < 2^w
  | .min => 2*x < 2^w ∧ 2*y < 2^w
  | op => op.nat x y < 2^w

def Expr.valid (w : ℕ) (m : ℕ → ℕ) : Expr → Prop
  | .lit n => n < 2^w
  | .reg i => Outside 64 i
  | .load a => a.valid w m ∧ Outside 64 (a.eval m)
  | .bin op a b => a.valid w m ∧ b.valid w m ∧ op.valid w (a.eval m) (b.eval m)

/-- The choice of word width leaves all compared operands in the lower unsigned half. -/
theorem sub_sign {w} (x y : BitVec w) (hx : 2*x.toNat < 2^w) (hy : 2*y.toNat < 2^w) :
    (x-y).msb = decide (x.toNat < y.toNat) := by
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.msb_eq_true_iff_two_mul_ge, decide_eq_true_eq]
  by_cases lt : x.toNat < y.toNat
  · rw [BitVec.toNat_sub_of_lt (show x < y from lt)]
    omega
  · rw [BitVec.toNat_sub_of_le (show y ≤ x from Nat.le_of_not_gt lt)]
    omega

private theorem const_eval {w} (s : State w) (r n : ℕ) (hr : r+1 < 128) :
    ∃ t, straight (constCode r n) s = some t ∧ t.mem r = BitVec.ofNat w n ∧ Frame r s t := by
  rw [constCode]
  split
  next hz =>
    subst n
    exact ⟨_,rfl,by simp,framePut s _ (le_refl r) (by omega)⟩
  split
  next ho =>
    subst n
    exact ⟨_,rfl,by simp,framePut s _ (le_refl r) (by omega)⟩
  next hz ho =>
    obtain ⟨u, hu, hv, hf⟩ := const_eval s r (n/2) hr
    let twice := put u r (u.mem r + u.mem r)
    have htwo : twice.mem r = BitVec.ofNat w (n/2 + n/2) := by
      simp only [twice, put_here, hv, BitVec.ofNat_add]
    have ft := hf.trans (framePut u (u.mem r + u.mem r) (le_refl r) (by omega))
    by_cases hbit : n%2=1
    · let one := put twice (r+1) 1
      refine ⟨put one r (one.mem r + one.mem (r+1)), ?_, ?_, ?_⟩
      · simp [straight, hu, hbit, Prim.eval, twice, one]
      · rw [put_here, show one.mem r = twice.mem r from put_away twice (r+1) r 1 (by omega), htwo,
          show one.mem (r+1) = 1 from put_here ..]
        have eq : n = n/2+n/2+1 := by omega
        conv_rhs => rw [eq]
        simp [BitVec.ofNat_add]
      · exact (ft.trans (framePut twice 1 (by omega) hr)).trans (framePut one _ (le_refl r) (by omega))
    · refine ⟨twice, ?_, ?_, ft⟩
      · simp [straight, hu, hbit, Prim.eval, twice]
      · rw [htwo]; congr 1; omega
termination_by n
decreasing_by omega

private def Op.word {w} (op : Op) (x y : BitVec w) : BitVec w :=
  match op with
  | .add => x+y | .sub => if (x-y).msb then 0 else x-y
  | .mul => x*y | .div => x.udiv y | .mod => x.umod y
  | .min => if (x-y).msb then x else y
  | .pair => if (x-y).msb then y*y+x else (x*x+x)+y

private theorem straight_op {w} (s : State w) (r : ℕ) (op : Op) (room : r+2 < 128) :
    ∃ t, straight (op.emit r) s = some t ∧ t.mem r = op.word (s.mem r) (s.mem (r+1)) ∧ Frame r s t := by
  cases op <;> try exact ⟨_,rfl,put_here ..,framePut s _ (le_refl r) (by omega)⟩
  all_goals
    cases h : (s.mem r - s.mem (r+1)).msb <;>
      simp only [Op.emit, seqs, List.foldr, straight, Prim.eval, Option.bind_some, put_here, h,
        Bool.false_eq_true, if_false, if_true, Op.word] <;>
      refine ⟨_, rfl, ?_, ?_⟩
  all_goals simp [put]
  all_goals
    refine ⟨?_, rfl, rfl⟩
    intro i hi
    have h₀ : i ≠ r := by rcases hi with h | h <;> omega
    have h₂ : i ≠ r+2 := by rcases hi with h | h <;> omega
    simp [Function.update_of_ne, h₀, h₂]

private theorem nat_op {w} (x y : BitVec w) (op : Op) (valid : op.valid w x.toNat y.toNat) :
    (op.word x y).toNat = op.nat x.toNat y.toNat := by
  cases op with
  | sub =>
    rw [Op.word, sub_sign _ _ valid.1 valid.2]
    by_cases h : x.toNat < y.toNat
    · simp [h, Op.nat, Nat.sub_eq_zero_of_le h.le]
    · simp [h, Op.nat, BitVec.toNat_sub_of_le (show y ≤ x from Nat.le_of_not_gt h)]
  | add => exact (BitVec.toNat_add ..).trans (Nat.mod_eq_of_lt valid)
  | mul => exact (BitVec.toNat_mul ..).trans (Nat.mod_eq_of_lt valid)
  | div => exact BitVec.toNat_udiv
  | mod => exact BitVec.toNat_umod
  | min =>
    rw [Op.word, sub_sign _ _ valid.1 valid.2]
    by_cases h : x.toNat < y.toNat <;> simp [h, Op.nat, Nat.min_def] <;> omega
  | pair =>
    obtain ⟨hx,hy,hv⟩ := valid
    simp only [Op.word, sub_sign _ _ hx hy, decide_eq_true_eq, Op.nat]
    rw [Nat.pair] at hv ⊢
    split <;> simp_all [BitVec.toNat_add, BitVec.toNat_mul, Nat.mod_add_mod] <;> exact Nat.mod_eq_of_lt hv

theorem expr_eval {w} (e : Expr) (m : ℕ → ℕ) (valid : e.valid w m) (r : ℕ)
    (lo : 64 ≤ r) (hi : r+e.need ≤ 128) (s : State w) (ha : Agrees s m) :
    ∃ t, straight (e.emit r) s = some t ∧ (t.mem r).toNat = e.eval m ∧ Frame r s t := by
  induction e generalizing r s with
  | lit n =>
    obtain ⟨t, ht, hv, hf⟩ := const_eval s r n (by simp [Expr.need] at hi; omega)
    exact ⟨t,ht,by rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt valid]; rfl,hf⟩
  | reg i =>
    refine ⟨_, rfl, ?_, framePut s _ (le_refl r) (by simp [Expr.need] at hi; omega)⟩
    rw [put_here]
    exact ha i valid
  | load a ih =>
    obtain ⟨u, hu, hv, hf⟩ := ih valid.1 r lo hi s ha
    refine ⟨put u r (u.mem (u.mem r).toNat), ?_, ?_, ?_⟩
    · simp [Expr.emit, straight, hu, Prim.eval]
    · rw [put_here, hv]; exact hf.agrees lo ha _ valid.2
    · exact hf.trans (framePut u _ (le_refl r) (by have := a.need_pos; change r+a.need ≤ 128 at hi; omega))
  | bin op a b ia ib =>
    change r+max 3 (max a.need (b.need+1)) ≤ 128 at hi
    obtain ⟨u, hu, hx, fu⟩ := ia valid.1 r lo (by omega) s ha
    obtain ⟨v, hv, hy, fv⟩ := ib valid.2.1 (r+1) (by omega) (by omega) u (fu.agrees lo ha)
    obtain ⟨t, ht, hz, ft⟩ := straight_op v r op (by omega)
    have hx' : (v.mem r).toNat = a.eval m := by rw [fv.mem r (Or.inl (by omega)), hx]
    refine ⟨t, ?_, ?_, (fu.trans (fv.lower (by omega))).trans ft⟩
    · simp [Expr.emit, straight, hu, hv, ht]
    · rw [hz, nat_op, hx', hy]; rfl
      simpa only [hx', hy] using valid.2.2

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM

structure Matches {w} (s : NatState) (v : State w) : Prop where
  mem : Agrees v s.mem
  input : v.input = s.input
  output : v.output = s.output

theorem Matches.frame {w r} {s : NatState} {u v : State w} (m : Matches s u) (f : Frame r u v)
    (lo : 64 ≤ r) : Matches s v :=
  ⟨f.agrees lo m.mem, f.input.trans m.input, f.output.trans m.output⟩

theorem Matches.put {w} {s : NatState} {v : State w} (m : Matches s v) (i : ℕ) (x : BitVec w) :
    Matches (s.put i x.toNat) (put v i x) := by
  refine ⟨?_,m.input,m.output⟩
  intro j hj
  by_cases eq : j=i
  · subst j; simp [NatState.put]
  · rw [put_away v i j x eq]; simpa [NatState.put, Function.update_of_ne eq] using m.mem j hj

def CompareOK (w : ℕ) (s : NatState) (a b : Expr) : Prop :=
  a.valid w s.mem ∧ b.valid w s.mem ∧ 2*a.eval s.mem < 2^w ∧ 2*b.eval s.mem < 2^w

/-- Natural-number semantics with explicit arithmetic and address preconditions.
One tick is charged per assignment or input/output operation and per guard evaluation. -/
abbrev NEval (w : ℕ) := Executes (fun s e => e.valid w s.mem) (CompareOK w) (fun x => x < 2^w)

/-- Static register disjointness. Each test and each two-argument store evaluates
its second operand starting at 65 in order to preserve register 64. -/
def Cmd.room : Cmd → Prop
  | .skip => True
  | .set r e => r < 64 ∧ 64+e.need ≤ 128
  | .read r => r < 64
  | .write e => 64+e.need ≤ 128
  | .store a e => 64+a.need ≤ 128 ∧ 65+e.need ≤ 128
  | .seq x y => x.room ∧ y.room
  | .ifLt a b x y => (64+a.need ≤ 128 ∧ 65+b.need ≤ 128) ∧ x.room ∧ y.room
  | .whileLt a b x => (64+a.need ≤ 128 ∧ 65+b.need ≤ 128) ∧ x.room

private theorem cmp_run {w} {s : NatState} {v : State w} {a b : Expr} (m : Matches s v)
    (ok : CompareOK w s a b) (room : 64+a.need ≤ 128 ∧ 65+b.need ≤ 128) :
    ∃ n u, n ≤ (testCode a b).size ∧ Exec (testCode a b) v n u ∧ Matches s u ∧
      (u.mem 64).msb = decide (a.eval s.mem < b.eval s.mem) := by
  obtain ⟨u, hu, hx, fu⟩ := expr_eval a _ ok.1 64 (by decide) room.1 v m.mem
  obtain ⟨z, hz, hy, fz⟩ := expr_eval b _ ok.2.1 65 (by decide) room.2 u ((m.frame fu (by decide)).mem)
  have he : straight (testCode a b) v = some (put z 64 (z.mem 64 - z.mem 65)) := by
    simp [testCode, straight, hu, hz, Prim.eval]
  obtain ⟨n,hn,hex⟩ := straight_exec he
  have hx' : (z.mem 64).toNat = a.eval s.mem := by rw [fz.mem 64 (Or.inl (by decide)), hx]
  refine ⟨n,_,hn,hex, ((m.frame fu (by decide)).frame fz (by decide)).frame
    (framePut z _ (le_refl 64) (by decide)) (le_refl 64), ?_⟩
  rw [put_here, sub_sign, hx', hy]
  · rw [hx']; exact ok.2.2.1
  · rw [hy]; exact ok.2.2.2

private theorem seq_inv {w} {a b : Block} {s t : State w} {n} (h : Exec (.seq a b) s n t) :
    ∃ i j u, n = i+j ∧ Exec a s i u ∧ Exec b u j t := by
  cases h with
  | seq ha hb => exact ⟨_,_,_,rfl,ha,hb⟩

/-- A fixed command has constant overhead per source tick, independent of the data,
word size, surrounding code, and number of loop iterations. -/
theorem NEval.compile {w c s t n} (he : NEval w c s n t) (room : c.room) (K : ℕ)
    (budget : c.emit.size + 2 ≤ K) (v : State w) (hm : Matches s v) :
    ∃ k z, k ≤ K*n ∧ Exec c.emit v k z ∧ Matches t z := by
  induction he generalizing v with
  | skip => exact ⟨0,v,by simp,.skip _,hm⟩
  | @set r e s ok =>
    obtain ⟨u,hu,hv,fu⟩ := expr_eval e _ ok 64 (by decide) room.2 v hm.mem
    obtain ⟨k,hk,hx⟩ := straight_exec hu
    refine ⟨k+1,put u r (u.mem 64), ?_, .seq hx (.prim rfl), ?_⟩
    · simp [Cmd.emit,Block.size] at budget; omega
    · simpa only [hv] using (hm.frame fu (by decide)).put r (u.mem 64)
  | @store a e s ha ext ok =>
    obtain ⟨u,hu,ax,fu⟩ := expr_eval a _ ha 64 (by decide) room.1 v hm.mem
    obtain ⟨z,hz,ex,fz⟩ := expr_eval e _ ok 65 (by decide) room.2 u ((hm.frame fu (by decide)).mem)
    obtain ⟨k,hk,hx⟩ := straight_exec hu
    obtain ⟨j,hj,hy⟩ := straight_exec hz
    have ax' : (z.mem 64).toNat = a.eval s.mem := by rw [fz.mem 64 (Or.inl (by decide)), ax]
    refine ⟨k+(j+1), put z (z.mem 64).toNat (z.mem 65), ?_, .seq hx (.seq hy (.prim rfl)), ?_⟩
    · simp [Cmd.emit,Block.size] at budget; omega
    · rw [ax']
      simpa only [ex] using (((hm.frame fu (by decide)).frame fz (by decide)).put (a.eval s.mem) (z.mem 65))
  | @read r s x xs hx bound =>
    have hv : v.input = x :: xs := hm.input.trans hx
    let word := BitVec.ofNat w x
    have hw : word.toNat = x := by simp [word, Nat.mod_eq_of_lt bound]
    let z := {put v r word with input := xs}
    refine ⟨1,z,by simp [Cmd.emit,Block.size] at budget; omega,.prim ?_, ?_⟩
    · simp [Prim.eval, hv, z, word]
    · have h := (hm.put r word).mem
      rw [hw] at h
      exact ⟨h,rfl,hm.output⟩
  | @write e s ok =>
    obtain ⟨u,hu,hv,fu⟩ := expr_eval e _ ok 64 (by decide) room v hm.mem
    obtain ⟨k,hk,hx⟩ := straight_exec hu
    have mu := hm.frame fu (by decide)
    exact ⟨k+1,_,by simp [Cmd.emit,Block.size] at budget; omega,.seq hx (.prim rfl),
      mu.mem, mu.input, by simp [hv, mu.output]⟩
  | @seq a b s u t m n left right ia ib =>
    simp only [Cmd.emit, Block.size] at budget
    obtain ⟨i,z,hi,hx,hz⟩ := ia room.1 (by omega) v hm
    obtain ⟨j,q,hj,hy,hq⟩ := ib room.2 (by omega) z hz
    exact ⟨i+j,q, by rw [Nat.mul_add]; omega,.seq hx hy,hq⟩
  | @yes a b x y s n t ok test step ih =>
    simp only [Cmd.emit, Block.size] at budget
    obtain ⟨i,z,hi,hc,hz,cmp⟩ := cmp_run hm ok room.1
    obtain ⟨j,q,hj,hy,hq⟩ := ih room.2.1 (by omega) z hz
    exact ⟨i+(1+j),q,by rw [Nat.mul_add, Nat.mul_one]; omega,
      .seq hc (.yes (by simpa [test] using cmp) hy),hq⟩
  | @no a b x y s n t ok test step ih =>
    simp only [Cmd.emit, Block.size] at budget
    obtain ⟨i,z,hi,hc,hz,cmp⟩ := cmp_run hm ok room.1
    obtain ⟨j,q,hj,hy,hq⟩ := ih room.2.2 (by omega) z hz
    exact ⟨i+(1+j+1),q,by rw [Nat.mul_add, Nat.mul_one]; omega,
      .seq hc (.no (by simpa [Nat.not_lt.mpr test] using cmp) hy),hq⟩
  | @stop a b x s ok test =>
    simp only [Cmd.emit, Block.size] at budget
    obtain ⟨i,z,hi,hc,hz,cmp⟩ := cmp_run hm ok room.1
    exact ⟨i+2,z,by omega,.seq hc (.stop (by simpa [Nat.not_lt.mpr test] using cmp)),hz⟩
  | @more a b x s u t m n ok test body rest ib ir =>
    obtain ⟨i,z,hi,hc,hz,cmp⟩ := cmp_run hm ok room.1
    obtain ⟨j,v',hj,hb,hv'⟩ := ib room.2 (by simp only [Cmd.emit, Block.size] at budget; omega) z hz
    obtain ⟨k,q,hk,hr,hq⟩ := ir room budget v' hv'
    obtain ⟨g,f,mid,eq,hg,hl⟩ := seq_inv hr
    refine ⟨i+(1+(j+g)+1+f),q,?_, .seq hc (.more (by simpa [test] using cmp) (.seq hb hg) hl),hq⟩
    simp only [Cmd.emit, Block.size] at budget
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM

/-- Only literal, register, and loaded data values have to fit under R. An address
computed transiently by nested pairings may be much larger. -/
def Expr.degree : Expr → ℕ
  | .lit _ | .reg _ => 1
  | .load a => a.degree
  | .bin _ a b => 2 * max a.degree b.degree

private theorem degree_pos (e : Expr) : 0 < e.degree := by induction e <;> simp [Expr.degree, *]

private theorem op_bound (op : Op) {x y p : ℕ} (hp : 2 ≤ p) (hx : x < p) (hy : y < p) :
    op.nat x y < p^2 := by
  have large : p ≤ p^2 := by nlinarith
  cases op with
  | add => dsimp [Op.nat]; nlinarith [Nat.mul_le_mul_right p hp]
  | sub => exact (Nat.sub_le ..).trans_lt (hx.trans_le large)
  | mul => dsimp [Op.nat]; rw [pow_two]; exact Nat.mul_lt_mul_of_le_of_lt (by omega) hy (by omega)
  | div => exact (Nat.div_le_self ..).trans_lt (hx.trans_le large)
  | mod => exact (Nat.mod_le ..).trans_lt (hx.trans_le large)
  | min => exact (min_le_left ..).trans_lt (hx.trans_le large)
  | pair => exact (Nat.pair_lt_max_add_one_sq x y).trans_le (Nat.pow_le_pow_left (by omega) _)

theorem Expr.small_bound {R m} (e : Expr) (hR : 2 ≤ R) (h : e.small R m) :
    e.eval m < R^e.degree := by
  have one_le (k : ℕ) (hk : 0 < k) : R ≤ R^k := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < R) (show 1 ≤ k by omega)
  induction e with
  | lit n => simpa [eval, degree, small] using h
  | reg r => simpa [eval, degree] using h.2
  | load a ia => exact h.2.2.trans_le (one_le _ (degree_pos a))
  | bin op a b ia ib =>
    let k := max a.degree b.degree
    have am : a.degree ≤ k := le_max_left ..; have bm : b.degree ≤ k := le_max_right ..
    have bound := op_bound op (hR.trans (one_le k ((degree_pos a).trans_le am)))
      ((ia h.1).trans_le (Nat.pow_le_pow_right (by omega) am))
      ((ib h.2).trans_le (Nat.pow_le_pow_right (by omega) bm))
    simpa [eval,degree,k, ← pow_mul, Nat.mul_comm] using bound

theorem Expr.fits {R w m} (e : Expr) (hR : 2 ≤ R) (h : e.small R m)
    (wide : R^(e.degree+1) ≤ 2^w) :
    e.valid w m ∧ 2*e.eval m < 2^w := by
  have bounds (x : Expr) (small : x.small R m) (deg : x.degree ≤ e.degree) :
      2*x.eval m < 2^w := by
    have h₁ := (x.small_bound hR small).trans_le (Nat.pow_le_pow_right (by omega) deg)
    rw [pow_succ] at wide
    exact (Nat.mul_lt_mul_of_pos_left h₁ (by decide : 0<2)).trans_le
      ((by nlinarith [Nat.mul_le_mul_right (R^e.degree) hR] : 2*R^e.degree ≤ R^e.degree * R).trans wide)
  refine ⟨?_,bounds _ h le_rfl⟩
  induction e with
  | lit n => have := bounds _ h le_rfl; change n < 2^w; change 2*n < _ at this; omega
  | reg i => exact h.1
  | load a ia =>
    have ⟨ha, he, _⟩ := h
    exact ⟨ia ha wide (fun x hx d => bounds x hx d), he⟩
  | bin op a b ia ib =>
    have da : a.degree ≤ (Expr.bin op a b).degree := by simp [degree]; omega
    have db : b.degree ≤ (Expr.bin op a b).degree := by simp [degree]; omega
    have va := ia h.1 ((Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ da)).trans wide)
      (fun x hx d => bounds x hx (d.trans da))
    have vb := ib h.2 ((Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ db)).trans wide)
      (fun x hx d => bounds x hx (d.trans db))
    have smallResult := bounds _ h le_rfl
    change 2*op.nat _ _ < _ at smallResult
    have result : op.nat (a.eval m) (b.eval m) < 2^w := by omega
    have xa := bounds a h.1 da; have xb := bounds b h.2 db
    exact ⟨va,vb,by cases op <;> first | exact ⟨xa,xb,result⟩ | exact ⟨xa,xb⟩ | exact result⟩

def Cmd.degree : Cmd → ℕ
  | .skip | .read _ => 1
  | .set _ e | .write e => e.degree
  | .store a e => max a.degree e.degree
  | .seq x y => max x.degree y.degree
  | .ifLt a b x y => max (max a.degree b.degree) (max x.degree y.degree)
  | .whileLt a b x => max (max a.degree b.degree) x.degree

theorem BEval.to_words {R w c s n t} (run : BEval R c s n t) (hR : 2 ≤ R)
    (wide : R^(c.degree+1) ≤ 2^w) : NEval w c s n t := by
  have lower {j k : ℕ} (d : j ≤ k) (hw : R^(k+1) ≤ 2^w) : R^(j+1) ≤ 2^w :=
    (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ d)).trans hw
  have cmp {s : NatState} {a b : Expr} {k} (ok : a.small R s.mem ∧ b.small R s.mem)
      (ha : a.degree ≤ k) (hb : b.degree ≤ k) (hw : R^(k+1) ≤ 2^w) : CompareOK w s a b := by
    obtain ⟨va,ra⟩ := a.fits hR ok.1 (lower ha hw)
    obtain ⟨vb,rb⟩ := b.fits hR ok.2 (lower hb hw)
    exact ⟨va,vb,ra,rb⟩
  induction run with
  | skip => exact .skip _
  | @set r e s ok => exact .set (e.fits hR ok wide).1
  | @store a e s ha ext ok =>
    exact .store (a.fits hR ha (lower (le_max_left ..) wide)).1 ext
      (e.fits hR ok (lower (le_max_right ..) wide)).1
  | read hx bound =>
    apply Executes.read hx
    apply lt_of_lt_of_le bound
    exact (show R ≤ R^(1+1) by simp [pow_succ]; nlinarith [Nat.mul_le_mul_right R hR]).trans wide
  | @write e s ok => exact .write (e.fits hR ok wide).1
  | seq _ _ ia ib => exact .seq (ia (lower (le_max_left ..) wide)) (ib (lower (le_max_right ..) wide))
  | yes ok test _ ih =>
    exact .yes (cmp ok ((le_max_left ..).trans (le_max_left ..)) ((le_max_right ..).trans (le_max_left ..)) wide)
      test (ih (lower ((le_max_left ..).trans (le_max_right ..)) wide))
  | no ok test _ ih =>
    exact .no (cmp ok ((le_max_left ..).trans (le_max_left ..)) ((le_max_right ..).trans (le_max_left ..)) wide)
      test (ih (lower ((le_max_right ..).trans (le_max_right ..)) wide))
  | stop ok test =>
    exact .stop (cmp ok ((le_max_left ..).trans (le_max_left ..)) ((le_max_right ..).trans (le_max_left ..)) wide) test
  | more ok test _ _ ib ir =>
    exact .more (cmp ok ((le_max_left ..).trans (le_max_left ..)) ((le_max_right ..).trans (le_max_left ..)) wide)
      test (ib (lower (le_max_right ..) wide)) (ir wide)

theorem cap_ge (σ : ℕ) : 128 < cap σ := by
  have := Nat.pow_le_pow_left (show 3 ≤ σ+3 by omega) 8
  norm_num at this
  exact lt_of_lt_of_le (by decide : 128 < 6561) this

theorem cap_fits (c : Cmd) {σ w : ℕ}
    (wide : (8*(c.degree+1))*Nat.clog 2 (σ+3) ≤ w) :
    (cap σ)^(c.degree+1) ≤ 2^w := by
  have base := Nat.le_pow_clog (b := 2) (by decide) (σ+3)
  rw [cap, ← pow_mul]
  calc
    _ ≤ (2 ^ Nat.clog 2 (σ+3)) ^ (8*(c.degree+1)) := Nat.pow_le_pow_left base _
    _ ≤ _ := by rw [← pow_mul, Nat.mul_comm]; exact Nat.pow_le_pow_right (by decide) wide

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

theorem relocate_code (b : Block) (origin delta : ℕ) :
    (b.code origin).map (relocate delta) = b.code (delta+origin) := by
  induction b generalizing origin with
  | skip => rfl
  | prim p => cases p <;> rfl
  | seq x y ix iy => simp [Block.code, ix, iy, Nat.add_assoc]
  | branch r x y ix iy => simp [Block.code, relocate, ix, iy, Nat.add_assoc]
  | loop r x ix => simp [Block.code, relocate, ix, Nat.add_assoc]

theorem At.self (P : Program) : At P 0 P := by intro i hi; simp

structure LinkLayout (build erase query : Program) : Prop where
  buildAt : At (link build erase query) 0 build
  guardAt : At (link build erase query) build.length
    [.read 0,.one 1,.sub 2 0 1,.bltz 2 (build.length+4+query.length+1)]
  queryAt : At (link build erase query) (build.length+4) (query.map (relocate (build.length+4)))
  queryReturn : (link build erase query)[build.length+4+query.length]? = some (.jmp build.length)
  eraseAt : At (link build erase query) (build.length+4+query.length+1)
    (erase.map (relocate (build.length+4+query.length+1)))
  eraseReturn : (link build erase query)[build.length+4+query.length+1+erase.length]? = some (.jmp build.length)

theorem link_layout (build erase query : Program) : LinkLayout build erase query := by
  let P := link build erase query
  have all := At.self P
  conv at all => arg 3; simp only [P, link, List.append_assoc]
  have tail := all.right
  simp only [Nat.zero_add] at tail
  have branch := tail.right
  simp only [List.length_cons,List.length_nil] at branch
  have afterQuery := branch.right
  simp only [List.length_map] at afterQuery
  have eraseCode := At.right (x := [Instr.jmp build.length]) afterQuery
  have afterErase := eraseCode.right
  simp only [List.length_map] at afterErase
  exact ⟨all.left,tail.left,branch.left,afterQuery.head,eraseCode.left,afterErase.head⟩

theorem done_fixed {P : Program} {w} {ω : ℕ → BitVec w} {st : Config w}
    (h : IsCompleted P st) : step P ω st = st := by
  obtain ⟨⟨r, hr⟩, hi⟩ := h
  rw [step, hr, hi]

/-- At a blocked read the machine is a fixed point, so any reached blocked
configuration is also the first completed configuration. -/
theorem finish {P : Program} {w} {ω : ℕ → BitVec w} {st : Config w} {k}
    (h : IsCompleted P (run P ω st k)) :
    LeReal (time P ω st) k ∧ complete P ω st = some (run P ω st k) := by
  have ub : time P ω st ≤ (k : ℕ∞) := iInf_le_of_le k (iInf_le_of_le h le_rfl)
  obtain ⟨m,hm,hl⟩ := ENat.le_natCast_iff.mp ub
  refine ⟨⟨m,hm,by exact_mod_cast hl⟩, ?_⟩
  classical
  have ex : ∃ t, IsCompleted P (run P ω st t) := ⟨k,h⟩
  rw [complete, dif_pos ex]
  have first := Nat.find_min' ex h
  have fin := done_fixed (ω := ω) (Nat.find_spec ex)
  have heq : run P ω st k = run P ω st (Nat.find ex) := by
    conv_lhs => rw [show k = Nat.find ex + (k-Nat.find ex) by omega, run_add]
    exact Function.iterate_fixed fin _
  rw [heq]

private def initial {w} (v : State w) : NatState := ⟨fun i => (v.mem i).toNat,v.input,v.output⟩
private theorem initial_matches {w} (v : State w) : Matches (initial v) v := ⟨fun _ _ => rfl,rfl,rfl⟩

/-- All occupied data addresses lie outside the expression scratch window. -/
theorem layout_congr {f g : ℕ → ℕ} {pts S} (h : Layout f pts S)
    (four : g 4 = f 4) (heap : ∀ i ≥ 128, g i = f i) : Layout g pts S := by
  have ha (a b c d) : g (addr a b c d) = f (addr a b c d) := heap _ (by simp [addr])
  simpa only [Layout, four, ha] using h

theorem represents_of_layout {w} {s : NatState} {st : Config w} {pts S} (m : Matches s (view st))
    (h : Layout s.mem pts S) : Represents st pts S :=
  layout_congr h (m.mem 4 (Or.inl (by decide))) (fun i hi => m.mem i (Or.inr hi))

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

theorem dispatch {w : ℕ} (hw : 0 < w) (build erase query : Program)
    (ω : ℕ → BitVec w) (st : Config w) (atEntry : st.pc = build.length)
    (args : List ℕ) (report : Bool) :
    let P := link build erase query
    let start := feed st ((if report then 1 else 0) :: args)
    let u := run P ω start 4
    u.pc = (if report then build.length+4 else build.length+4+query.length+1) ∧
    u.input = args ∧ u.output = st.output ∧
    (∀ i, 2 < i → u.mem i = st.mem i) := by
  let P := link build erase query
  let tag : ℕ := if report then 1 else 0
  let start := feed st (tag::args)
  let a := {start.assign 0 (BitVec.ofNat w tag) with input := args}
  let b := a.assign 1 1
  let c := b.assign 2 (b.mem 0 - b.mem 1)
  have guard := (link_layout build erase query).guardAt
  have hp : start.pc = build.length := atEntry
  have ha : step P ω start = a := by
    rw [step, hp, guard.head]
    rfl
  have ap : a.pc = build.length+1 := by dsimp [a,Config.assign]; rw [hp]
  have hb : step P ω a = b := by rw [step, ap, guard.tail.head]
  have bp : b.pc = build.length+2 := by dsimp [b,Config.assign]; rw [ap]
  have hc : step P ω b = c := by rw [step, bp, guard.tail.tail.head]
  have cp : c.pc = build.length+3 := by dsimp [c,Config.assign]; rw [bp]
  have word : c.mem 2 = BitVec.ofNat w tag - 1 := by simp [c,b,a,Config.assign]
  change (step P ω (step P ω (step P ω (step P ω start)))).pc = _ ∧ _
  have final : (run P ω start 4) = step P ω c := by
    change step P ω (step P ω (step P ω (step P ω start))) = _
    rw [ha,hb,hc]
  change (run P ω start 4).pc = _ ∧ (run P ω start 4).input = _ ∧
    (run P ω start 4).output = _ ∧ ∀ i, _ → (run P ω start 4).mem i = _
  have jumpInstr : P[c.pc]? = some (.bltz 2 (build.length+4+query.length+1)) :=
    cp ▸ guard.tail.tail.tail.head
  have last : step P ω c = if (BitVec.ofNat w tag - 1).msb
      then {c with pc := build.length+4+query.length+1} else {c with pc := build.length+4} := by
    rw [step, jumpInstr]
    simp only [word, cp]
  rw [final, last]
  have onesMSB : (BitVec.allOnes w).msb = true := by cases w <;> simp_all [BitVec.msb_allOnes]
  have hi : c.input = args := rfl
  have ho : c.output = st.output := rfl
  have mem (i : ℕ) (h : 2 < i) : c.mem i = st.mem i := by
    simp [c,b,a,start,feed,Config.assign,Function.update_of_ne (by omega : i ≠ 2),
      Function.update_of_ne (by omega : i ≠ 1), Function.update_of_ne (by omega : i ≠ 0)]
  cases report <;> simp [tag, BitVec.neg_one_eq_allOnes, onesMSB, hi, ho] <;> exact mem

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

theorem H_bound (pts : Points) : 1 ≤ L pts ∧ (H pts.length : ℝ) ≤ 3 * L pts := by
  have lg := Real.logb_le_logb_of_le (b := 2) (x := 2) (y := (pts.length:ℝ)+2)
    (by norm_num) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) pts.length])
  rw [Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)] at lg
  change 1 ≤ L pts at lg
  refine ⟨lg,?_⟩
  have h : (height pts.length : ℝ) ≤ (Nat.clog 2 (pts.length+2) : ℝ) := by
    exact_mod_cast Nat.clog_mono_right 2 (show max 1 pts.length ≤ pts.length+2 by omega)
  rw [← Real.natCeil_logb_natCast] at h
  push_cast at h
  have hb := h.trans_lt (Nat.ceil_lt_add_one (a := L pts) (by linarith))
  simp only [H,Nat.cast_add,Nat.cast_one]
  linarith

def factor (c : Cmd) := c.emit.size+2
def widthFactor (c : Cmd) := 8*(c.degree+1)

theorem execute_trace {c : Cmd} {σ w s n t} (run : BEval (cap σ) c s n t) (room : c.room)
    (wide : widthFactor c * Nat.clog 2 (σ+3) ≤ w) {P : Program} (ω : ℕ → BitVec w)
    (st : Config w) (pc : ℕ) (hp : st.pc = pc) (hcode : At P pc (c.emit.code pc))
    (matched : Matches s (view st)) :
    ∃ k, k ≤ factor c*n ∧ (DynBrooks.run P ω st k).pc = pc+c.emit.size ∧
      Matches t (view (DynBrooks.run P ω st k)) := by
  have he := run.to_words (w := w) (by have := cap_ge σ; omega) (cap_fits _ wide)
  obtain ⟨k,z,hk,hz,hm⟩ := he.compile room (factor c) le_rfl _ matched
  obtain ⟨hp',hv⟩ := hz.sound P ω pc st hcode hp rfl
  exact ⟨k,hk,hp',hv ▸ hm⟩

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

theorem leReal_trans {n : ℕ∞} {a b : ℝ} (h : LeReal n a) (le : a ≤ b) : LeReal n b := by
  obtain ⟨m,hm,hl⟩ := h; exact ⟨m,hm,hl.trans le⟩

def observe {w} (st : Config w) : NatState := ⟨fun i => (st.mem i).toNat,st.input,st.output⟩
theorem observe_matches {w} (st : Config w) : Matches (observe st) (view st) :=
  ⟨fun _ _ => rfl,rfl,rfl⟩

/-- Running the selected operation, including the dispatch and its final jump,
adds five instructions to the compiled fragment cost. -/
theorem native_operation {σ w n} {P : Program} {ω : ℕ → BitVec w} {start : Config w}
    {s t : NatState} {cmd : Cmd} {base entry : ℕ}
    (wide : widthFactor cmd * Nat.clog 2 (σ+3) ≤ w) (room : cmd.room)
    (he : BEval (cap σ) cmd s n t) (empty : t.input = [])
    (pre : (run P ω start 4).pc = base) (initialState : Matches s (view (run P ω start 4)))
    (code : At P base (cmd.emit.code base)) (ret : P[base+cmd.emit.size]? = some (.jmp entry))
    (guard : P[entry]? = some (.read 0)) :
    ∃ st, complete P ω start = some st ∧ st.pc = entry ∧ Matches t (view st) ∧
      LeReal (time P ω start) ((factor cmd * n + 5 : ℕ) : ℝ) := by
  obtain ⟨k,hk,hpc,hm⟩ := execute_trace he room wide ω _ base pre code initialState
  let mid := run P ω (run P ω start 4) k
  let final := {mid with pc := entry}
  have jump : step P ω mid = final := by rw [step, show P[mid.pc]? = _ from hpc ▸ ret]
  have reached : run P ω start (4+k+1) = final := by rw [run_add, run_add]; exact jump
  have done : IsCompleted P final := ⟨⟨0,guard⟩,hm.input.trans empty⟩
  obtain ⟨ht,hc⟩ := finish (reached ▸ done)
  rw [reached] at hc
  refine ⟨final,hc,rfl,hm,leReal_trans ht ?_⟩
  exact_mod_cast (show 4+k+1 ≤ factor cmd*n+5 by omega)

theorem wide_pos {c : Cmd} {σ w} (hw : widthFactor c * Nat.clog 2 (σ+3) ≤ w) : 0 < w :=
  lt_of_lt_of_le (Nat.mul_pos (by dsimp [widthFactor]; positivity)
      (Nat.clog_pos (by decide) (by omega))) hw

private noncomputable instance decRoom (c : Cmd) : Decidable c.room := by
  induction c <;> simp only [Cmd.room] <;> infer_instance

set_option maxRecDepth 8192 in
theorem build_room : buildCmd.room := by decide
set_option maxRecDepth 8192 in
theorem erase_room : eraseCmd.room := by decide
set_option maxRecDepth 8192 in
theorem report_room : reportCmd.room := by decide

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

set_option maxRecDepth 8192

theorem build_of_trace (htrace : BuildTrace) : BuildNative buildProgram := by
  obtain ⟨B,hbuild⟩ := htrace
  refine ⟨(3:ℝ)*(factor buildCmd)*B,widthFactor buildCmd,by positivity,?_⟩
  intro erase query pts σ w hwords wide ω
  obtain ⟨n,t,he,hn,empty,layout⟩ := hbuild pts σ hwords
  let P := link buildProgram erase query
  let start := initConfig w (pointWords pts)
  have matched : Matches (zeroInput pts) (view start) := ⟨fun _ _ => rfl,rfl,rfl⟩
  have linking := link_layout buildProgram erase query
  obtain ⟨k,hk,hpc,hm⟩ := execute_trace he build_room wide ω start 0 rfl linking.buildAt matched
  have pc : (run P ω start k).pc = buildProgram.length := by simpa [buildProgram,P] using hpc
  have done : IsCompleted P (run P ω start k) := ⟨⟨0,pc ▸ linking.guardAt.head⟩,hm.input.trans empty⟩
  obtain ⟨ht,hc⟩ := finish done
  refine ⟨leReal_trans ht ?_,_,hc,pc,hm.input.trans empty,represents_of_layout hm layout⟩
  have nbound : k ≤ factor buildCmd*(B*(pts.length+1)*H pts.length) := hk.trans (Nat.mul_le_mul_left _ hn)
  have realBound : (k : ℝ) ≤ (factor buildCmd : ℝ)*(B*((pts.length : ℝ)+1)*(H pts.length : ℝ)) := by exact_mod_cast nbound
  calc
    _ ≤ _ := realBound
    _ ≤ (factor buildCmd : ℝ)*(B*((pts.length : ℝ)+1)*(3*L pts)) := by
      gcongr; exact (H_bound pts).2
    _ = _ := by ring

theorem erase_of_trace (htrace : EraseTrace) : EraseNative eraseProgram := by
  obtain ⟨D,herase⟩ := htrace
  let F : ℝ := factor eraseCmd
  refine ⟨9*F*D+5,widthFactor eraseCmd,by dsimp [F]; positivity,?_⟩
  intro build query pts S i σ w hS live hpts hop wide ω st ready
  let P := link build eraseProgram query
  let start := feed st (RROp.del i).words
  let before := run P ω start 4
  let s := observe before
  have linkFacts := link_layout build eraseProgram query
  obtain ⟨pc,input,out,mem⟩ := dispatch (wide_pos wide) build eraseProgram query ω st ready.1 [i] false
  have ls : Layout s.mem pts S := layout_congr (f := fun z => (st.mem z).toNat) ready.2.2 (congrArg BitVec.toNat (mem 4 (by decide)))
    (fun a ha => congrArg BitVec.toNat (mem a (by omega)))
  obtain ⟨n,t,ht,cost,empty,layout⟩ := herase pts S i σ s hS live hpts hop input ls
  let base := build.length+4+query.length+1
  have hc : At P base (eraseCmd.emit.code base) := by
    simpa only [P, base, eraseProgram,relocate_code,Nat.add_zero] using linkFacts.eraseAt
  have ret : P[base+eraseCmd.emit.size]? = some (.jmp build.length) := by
    simpa only [P, base, eraseProgram,length_code] using linkFacts.eraseReturn
  obtain ⟨q,hq,pq,mq,tq⟩ := native_operation wide erase_room ht empty pc (observe_matches before)
    hc ret linkFacts.guardAt.head
  refine ⟨leReal_trans tq ?_,q,hq,pq,mq.input.trans empty, represents_of_layout mq layout⟩
  have hn : (n : ℝ) ≤ D*(H pts.length : ℝ)^2 := by exact_mod_cast cost
  have hl := H_bound pts
  have hL : 1 ≤ L pts ^ 2 := by nlinarith [sq_nonneg (L pts-1)]
  push_cast
  change F*n+5 ≤ (9*F*D+5)*L pts^2
  have hmul : F*n ≤ F*(D*(3*L pts)^2) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact hn.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hl.2 2) (Nat.cast_nonneg _))
  nlinarith

theorem report_of_trace (htrace : ReportTrace) : ReportNative reportProgram := by
  obtain ⟨Q,hreport⟩ := htrace
  let F : ℝ := factor reportCmd
  refine ⟨3*F*Q+5,widthFactor reportCmd,by dsimp [F]; positivity,?_⟩
  intro build erase pts S a b c d σ w hS hpts hop wide ω st ready
  let P := link build erase reportProgram
  let start := feed st (RROp.report a b c d).words
  let before := run P ω start 4
  let s := observe before
  have linkFacts := link_layout build erase reportProgram
  obtain ⟨pc,input,out,mem⟩ := dispatch (wide_pos wide) build erase reportProgram ω st ready.1 [a,b,c,d] true
  have ls : Layout s.mem pts S := layout_congr (f := fun z => (st.mem z).toNat) ready.2.2 (congrArg BitVec.toNat (mem 4 (by decide)))
    (fun j hj => congrArg BitVec.toNat (mem j (by omega)))
  obtain ⟨n,t,lo,hi,ht,empty,layout,hhi,hx,hcount,cost⟩ := hreport pts S a b c d σ s hS hpts hop input ls
  let base := build.length+4
  have hc : At P base (reportCmd.emit.code base) := by
    simpa only [P, base, reportProgram,relocate_code,Nat.add_zero] using linkFacts.queryAt
  have ret : P[base+reportCmd.emit.size]? = some (.jmp build.length) := by
    simpa only [P, base, reportProgram,length_code] using linkFacts.queryReturn
  obtain ⟨q,hq,pq,mq,tq⟩ := native_operation wide report_room ht empty pc (observe_matches before)
    hc ret linkFacts.guardAt.head
  have outEq : q.output.drop st.output.length = t.output.drop s.output.length := by
    rw [show q.output = t.output from mq.output, show s.output = st.output from out]
  refine ⟨lo,hi,q,hhi,hx,hq,⟨pq,mq.input.trans empty,represents_of_layout mq layout⟩,?_,leReal_trans tq ?_⟩
  · simpa only [outEq,H] using hcount
  · let m : ℝ := (cover (H pts.length) 0 lo hi).length
    let k : ℝ := (t.output.drop s.output.length).length
    have hn : (n : ℝ) ≤ Q*((m+1)*(H pts.length : ℝ)+k) := by dsimp only [m,k]; exact_mod_cast cost
    have hl := H_bound pts
    have hF : 0 ≤ F := Nat.cast_nonneg _
    have hQ : 0 ≤ (Q : ℝ) := Nat.cast_nonneg _
    have hk : 0 ≤ k := Nat.cast_nonneg _
    have hm : 0 ≤ m := Nat.cast_nonneg _
    rw [outEq]
    push_cast
    change F*n+5 ≤ (3*F*Q+5)*((m+1)*L pts+k)
    have hmul : F*n ≤ F*(Q*((m+1)*(3*L pts)+k)) := by
      apply mul_le_mul_of_nonneg_left _ hF
      exact hn.trans (mul_le_mul_of_nonneg_left
        (add_le_add_left (mul_le_mul_of_nonneg_left hl.2 (by linarith : 0 ≤ m+1)) k) hQ)
    have unit : 1 ≤ (m+1)*L pts+k := by
      nlinarith [mul_nonneg hm (by linarith : 0 ≤ L pts)]
    nlinarith [mul_nonneg (mul_nonneg hF hQ) hk]

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

@[simp] theorem xOrder_length (pts : Points) : (xOrder pts).length = pts.length := by simp [xOrder]

theorem xOrder_ids {pts : Points} {i : ℕ} : i ∈ xOrder pts ↔ i < pts.length := by simp [xOrder]

theorem xOrder_nodup (pts : Points) : (xOrder pts).Nodup := by
  exact (List.mergeSort_perm ..).nodup_iff.mpr (List.nodup_range)


end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

@[simp] theorem catalog_length (pts : Points) (l b : ℕ) :
    (catalog pts l b).length = min (2^l) (pts.length-b*2^l) := by simp [catalog]

theorem catalog_mem_lt {pts : Points} {l b i : ℕ} (hm : i ∈ catalog pts l b) : i < pts.length :=
  xOrder_ids.mp (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_mergeSort.mp hm)))

theorem full_nextLive {ids : List ℕ} {S : Set ℕ} (all : ∀ i ∈ ids, i ∈ S) (j : ℕ) :
    nextLive ids S j = succID ids j := by
  classical
  by_cases inside : j+1 < ids.length
  · have hm := all _ (List.getElem_mem inside)
    simp only [nextLive,succID,List.drop_eq_getElem_cons inside,List.find?_cons, hm,decide_true,
      List.getElem?_eq_getElem inside]
  · have le : ids.length ≤ j+1 := by omega
    simp [nextLive,succID,List.drop_eq_nil_of_le le,List.getElem?_eq_none le]

theorem full_occupied {ids : List ℕ} {S : Set ℕ} (all : ∀ i ∈ ids, i ∈ S) {k r : ℕ}
    (inside : r*2^k < ids.length) : occupied ids S k r = 1 := by
  classical
  have len : 0 < ((ids.drop (r*2^k)).take (2^k)).length := by
    simp only [List.length_take,List.length_drop]; have := Nat.two_pow_pos k; omega
  let piece := (ids.drop (r*2^k)).take (2^k)
  have mem := List.getElem_mem len
  exact if_pos ⟨piece[0],mem,all _ (List.mem_of_mem_drop (List.mem_of_mem_take mem))⟩


end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

theorem bucket_layout_ok {pts m} (h : BucketLayout m pts) : Layout m pts {i | i < pts.length} := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro l hl b hb
  obtain ⟨slots,bits⟩ := h.2.2.2 l hl b hb
  rw [radix_bucket_correct] at slots bits
  have all (i) (hm : i ∈ catalog pts l b) : i ∈ {i | i < pts.length} := catalog_mem_lt hm
  refine ⟨fun j i hj => ?_,fun k hk r hr => ?_⟩
  · obtain ⟨a,b,c⟩ := slots j i hj
    exact ⟨a,b,fun _ => c.trans (full_nextLive all j).symm⟩
  · exact (bits k hk r hr).trans (full_occupied all hr).symm

private noncomputable instance decRoomRadix (c : Cmd) : Decidable c.room := by
  induction c <;> simp only [Cmd.room] <;> infer_instance
set_option maxRecDepth 8192 in
theorem radix_room : radixBuild.room := by decide

private theorem regroup_setup {R s k t} (run : BEval R ySetup s k t) :
    ∃ a b c u v, BEval R prepareYSort s a u ∧ BEval R sortX u b v ∧ BEval R restoreX v c t ∧ k = a+b+c := by
  cases run with | seq ha hrest =>
    cases hrest with | seq hb hrest =>
      cases hrest with | seq hc hskip =>
        cases hskip; exact ⟨_,_,_,_,_,ha,hb,hc,by omega⟩

theorem radix_build_trace (inputOK : ∀ pts σ, BoundedWords (pointWords pts) σ →
    BRun (cap σ) inputArrays (zeroInput pts) (3+8*pts.length) (InputPrefix pts pts.length))
    (sortOK : SortXTrace) (ys : YSetupTrace) (rows : BucketTrace) :
    ∃ B : ℕ, ∀ pts σ, BoundedWords (pointWords pts) σ →
    ∃ n s, BEval (cap σ) radixBuild (zeroInput pts) n s ∧ n ≤ B*(pts.length+1)*H pts.length ∧
      s.input = [] ∧ Layout s.mem pts {i | i < pts.length} := by
  obtain ⟨X,hx⟩ := sortOK; obtain ⟨Y,hy⟩ := ys; obtain ⟨Z,hz⟩ := rows
  refine ⟨8+X+Y+Z,?_⟩
  intro pts σ hw
  obtain ⟨i,u,hi,bi,ui⟩ := inputOK pts σ hw
  obtain ⟨j,v,hj,bj,vj⟩ := hx pts σ hw u ui
  obtain ⟨k,z,hk,bk,vk⟩ := hy pts σ hw v vj
  obtain ⟨a,b,c,t₁,t₂,ha,hb,hc,eq⟩ := regroup_setup hk
  obtain ⟨q,t,hq,bq,empty,layout⟩ := hz pts σ hw z vk
  refine ⟨i+(j+(a+(b+(c+(q+0))))),t,.seq hi (.seq hj (.seq ha (.seq hb (.seq hc (.seq hq (.skip _)))))),
    ?_,empty,bucket_layout_ok layout⟩
  have lower : 0 < H pts.length := by simp [H]
  have bi' : i ≤ 8*(pts.length+1)*H pts.length :=
    (by omega : i ≤ 8*(pts.length+1)).trans (Nat.le_mul_of_pos_right _ lower)
  simp only [Nat.add_mul]; omega

set_option maxRecDepth 8192 in
theorem radix_build_native (inputOK : ∀ pts σ, BoundedWords (pointWords pts) σ →
    BRun (cap σ) inputArrays (zeroInput pts) (3+8*pts.length) (InputPrefix pts pts.length))
    (sortOK : SortXTrace) (ys : YSetupTrace) (rows : BucketTrace) : BuildNative radixProgram := by
  obtain ⟨B,hbuild⟩ := radix_build_trace inputOK sortOK ys rows
  refine ⟨(3:ℝ)*(factor radixBuild)*B,widthFactor radixBuild,by positivity,?_⟩
  intro erase query pts σ w hwords wide ω
  obtain ⟨n,t,he,hn,empty,layout⟩ := hbuild pts σ hwords
  let P := link radixProgram erase query
  let start := initConfig w (pointWords pts)
  have matched : Matches (zeroInput pts) (view start) := ⟨fun _ _ => rfl,rfl,rfl⟩
  have linking := link_layout radixProgram erase query
  obtain ⟨k,hk,hpc,hm⟩ := execute_trace he radix_room wide ω start 0 rfl linking.buildAt matched
  have pc : (run P ω start k).pc = radixProgram.length := by simpa [radixProgram,P] using hpc
  have done : IsCompleted P (run P ω start k) := ⟨⟨0,pc ▸ linking.guardAt.head⟩,hm.input.trans empty⟩
  obtain ⟨ht,hc⟩ := finish done
  refine ⟨leReal_trans ht ?_,_,hc,pc,hm.input.trans empty,represents_of_layout hm layout⟩
  have nbound : k ≤ factor radixBuild*(B*(pts.length+1)*H pts.length) := hk.trans (Nat.mul_le_mul_left _ hn)
  have realBound : (k : ℝ) ≤ (factor radixBuild : ℝ)*(B*((pts.length : ℝ)+1)*(H pts.length : ℝ)) := by exact_mod_cast nbound
  calc
    _ ≤ _ := realBound
    _ ≤ (factor radixBuild : ℝ)*(B*((pts.length : ℝ)+1)*(3*L pts)) := by
      gcongr; exact (H_bound pts).2
    _ = _ := by ring

end DynApproxIdx.Main.RangeTree.RAM

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM

theorem solution : 
    ∃ (build : Program) (B : ℝ) (u : ℕ), 0 ≤ B ∧
    ∀ (erase query : Program) (pts : Points) (σ w : ℕ),
      BoundedWords (pointWords pts) σ → u * Nat.clog 2 (σ + 3) ≤ w →
      ∀ ω : ℕ → BitVec w,
        let P := link build erase query
        let start := initConfig w (pointWords pts)
        LeReal (time P ω start) (B * ((pts.length : ℝ) + 1) * L pts) ∧
        ∃ st, complete P ω start = some st ∧ Ready build.length st pts {i | i < pts.length} := by
  exact ⟨radixProgram, radix_build_native read_point_arrays sort_identifiers_by_x prepare_compressed_y_order scatter_catalogs_by_node⟩
