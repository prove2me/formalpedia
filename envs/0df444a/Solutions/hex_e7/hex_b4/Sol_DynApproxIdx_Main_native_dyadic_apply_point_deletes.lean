-- Prove2me | solution 1 for DynApproxIdx.Main.native_dyadic_apply_point_deletes
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T08:48:11.703715+00:00
-- url     : https://prove2.me/submissions/618e3939-5283-48dc-bffa-94d8f772da0a

import Mathlib
import Definitions.hex_2a.hex_87.Def_DynApproxIdx_Main_NativeDyadicScheduler
set_option autoImplicit false

namespace DynApproxIdx.Main.MachineLemmas

open DynBrooks

variable {w : ℕ}

theorem run_succ (P : Program) (ω : ℕ → BitVec w) (c : Config w) (t : ℕ) :
    run P ω c (t+1) = run P ω (step P ω c) t := by
  simp only [run]; exact Function.iterate_succ_apply _ _ _

theorem run_add_glue (P : Program) (ω : ℕ → BitVec w) (c : Config w) (m n : ℕ) :
    run P ω c (m + n) = run P ω (run P ω c n) m := by
  simp only [run]; exact Function.iterate_add_apply _ _ _ _

/-! ### BitVec <-> Nat helpers (no-overflow side conditions are explicit) -/

theorem toNat_lt (x : BitVec w) : x.toNat < 2 ^ w := x.isLt

theorem toNat_add_of_lt (x y : BitVec w) (h : x.toNat + y.toNat < 2 ^ w) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt h

theorem toNat_sub_of_le (x y : BitVec w) (h : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat := by
  rw [BitVec.toNat_sub]
  have hx := x.isLt
  have hy := y.isLt
  generalize 2 ^ w = M at *
  have e : M - y.toNat + x.toNat = (x.toNat - y.toNat) + M := by omega
  rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem toNat_umod (x y : BitVec w) : (BitVec.umod x y).toNat = x.toNat % y.toNat := by
  simp [BitVec.toNat_umod]

theorem toNat_udiv (x y : BitVec w) : (BitVec.udiv x y).toNat = x.toNat / y.toNat := by
  simp [BitVec.toNat_udiv]

theorem toNat_one (hw : 1 < 2 ^ w) : (1 : BitVec w).toNat = 1 := by
  show (BitVec.ofNat w 1).toNat = 1
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hw

theorem toNat_mul_of_lt (x y : BitVec w) (h : x.toNat * y.toNat < 2 ^ w) :
    (x * y).toNat = x.toNat * y.toNat := by
  rw [BitVec.toNat_mul]; exact Nat.mod_eq_of_lt h

theorem toNat_shl_one (l : BitVec w) (h : 2 ^ l.toNat < 2 ^ w) :
    ((1 : BitVec w) <<< l.toNat).toNat = 2 ^ l.toNat := by
  have hw : 1 < 2 ^ w := lt_of_le_of_lt (Nat.one_le_two_pow) h
  rw [BitVec.toNat_shiftLeft, toNat_one hw, Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt h

theorem toNat_shr (x l : BitVec w) : (x >>> l.toNat).toNat = x.toNat / 2 ^ l.toNat := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem msb_sub_zero (x : BitVec w) (hx : x.toNat < 2 ^ (w-1)) (hpos : 0 < x.toNat) :
    ((0 : BitVec w) - x).msb = true := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; simp at hx; omega
    · omega⟩
  have e : ((0 : BitVec (v+1)) - x).toNat = 2 ^ (v+1) - x.toNat := by
    rw [BitVec.toNat_sub]
    change (2 ^ (v+1) - x.toNat + 0) % 2 ^ (v+1) = _
    rw [Nat.add_zero]
    apply Nat.mod_eq_of_lt
    omega
  have h2 : 2 ^ (v+1) = 2 * 2 ^ v := by ring
  simp only [Nat.add_sub_cancel] at hx
  rw [BitVec.msb_eq_decide, e]
  simp only [Nat.add_sub_cancel, decide_eq_true_eq]
  omega


theorem msb_false_of_lt (x : BitVec w) (h : x.toNat < 2 ^ (w-1)) : x.msb = false := by
  rw [BitVec.msb_eq_decide]
  simp only [decide_eq_false_iff_not, Nat.not_le]
  exact h

theorem zero_sub_zero_msb : ((0 : BitVec w) - 0).msb = false := by
  simp [BitVec.msb_eq_decide]

/-! ### Straight-line instructions and their memory effect -/

def IsStraight : Instr → Prop
  | .one _ | .add _ _ _ | .sub _ _ _ | .mul _ _ _ | .udiv _ _ _ | .umod _ _ _
  | .band _ _ _ | .bor _ _ _ | .bxor _ _ _ | .shl _ _ _ | .shr _ _ _
  | .load _ _ | .store _ _ => True
  | _ => False

/-- Memory effect of a straight-line instruction. -/
def memStep (ins : Instr) (m : ℕ → BitVec w) : ℕ → BitVec w :=
  match ins with
  | .one i => Function.update m i 1
  | .add i j k => Function.update m i (m j + m k)
  | .sub i j k => Function.update m i (m j - m k)
  | .mul i j k => Function.update m i (m j * m k)
  | .udiv i j k => Function.update m i (BitVec.udiv (m j) (m k))
  | .umod i j k => Function.update m i (BitVec.umod (m j) (m k))
  | .band i j k => Function.update m i (m j &&& m k)
  | .bor i j k => Function.update m i (m j ||| m k)
  | .bxor i j k => Function.update m i (m j ^^^ m k)
  | .shl i j k => Function.update m i (m j <<< (m k).toNat)
  | .shr i j k => Function.update m i (m j >>> (m k).toNat)
  | .load i j => Function.update m i (m (m j).toNat)
  | .store i j => Function.update m (m i).toNat (m j)
  | _ => m

def memRun (L : List Instr) (m : ℕ → BitVec w) : ℕ → BitVec w :=
  L.foldl (fun m i => memStep i m) m

theorem step_straight (P : Program) (ω : ℕ → BitVec w) (c : Config w) (ins : Instr)
    (h : P[c.pc]? = some ins) (hs : IsStraight ins) :
    (step P ω c).pc = c.pc + 1 ∧ (step P ω c).mem = memStep ins c.mem := by
  cases ins <;> simp_all [IsStraight, step, memStep, Config.assign]

/-- Program `P` contains the instruction list `L` starting at `base` (targets already relocated). -/
def At (P : Program) (base : ℕ) (L : List Instr) : Prop :=
  ∀ i (h : i < L.length), P[base + i]? = some L[i]

theorem run_straight (P : Program) (ω : ℕ → BitVec w) :
    ∀ (L : List Instr) (base : ℕ) (c : Config w), At P base L → (∀ ins ∈ L, IsStraight ins) →
      c.pc = base →
      (run P ω c L.length).pc = base + L.length ∧
      (run P ω c L.length).mem = memRun L c.mem := by
  intro L
  induction L with
  | nil => intro base c _ _ hpc; exact ⟨by simpa [run] using hpc, rfl⟩
  | cons ins L ih =>
    intro base c hAt hS hpc
    have h0 : P[c.pc]? = some ins := by
      have := hAt 0 (by simp)
      simpa [hpc] using this
    obtain ⟨hp, hm⟩ := step_straight P ω c ins h0 (hS ins (by simp))
    have hAt' : At P (base+1) L := by
      intro i hi
      have := hAt (i+1) (by simpa using Nat.succ_lt_succ hi)
      rw [show base+1+i=base+(i+1) by omega]
      simpa using this
    obtain ⟨ih1, ih2⟩ := ih (base+1) (step P ω c) hAt' (fun x hx => hS x (by simp [hx])) (by rw [hp, hpc])
    rw [List.length_cons, run_succ]
    refine ⟨by rw [ih1]; omega, ?_⟩
    rw [ih2, hm]; rfl

/-- Cell values: `Val m a n` means cell `a` holds the number `n`. -/
def Val (m : ℕ → BitVec w) (a n : ℕ) : Prop := (m a).toNat = n

theorem val_update_self (m : ℕ → BitVec w) (a : ℕ) (v : BitVec w) :
    (Function.update m a v) a = v := by simp

theorem val_update_ne (m : ℕ → BitVec w) {a b : ℕ} (v : BitVec w) (h : b ≠ a) :
    (Function.update m a v) b = m b := by simp [Function.update_apply, h]

/-- relocation of branch targets, same as `RangeTree.relocate`. -/
def reloc (base : ℕ) : Instr → Instr
  | .bltz i dst => .bltz i (base + dst)
  | .jmp dst => .jmp (base + dst)
  | instr => instr

theorem step_bltz_taken (P : Program) (ω : ℕ → BitVec w) (c : Config w) {i l : ℕ}
    (h : P[c.pc]? = some (Instr.bltz i l)) (hm : (c.mem i).msb = true) :
    (step P ω c).pc = l ∧ (step P ω c).mem = c.mem := by
  simp [step, h, hm]

theorem step_bltz_fall (P : Program) (ω : ℕ → BitVec w) (c : Config w) {i l : ℕ}
    (h : P[c.pc]? = some (Instr.bltz i l)) (hm : (c.mem i).msb = false) :
    (step P ω c).pc = c.pc + 1 ∧ (step P ω c).mem = c.mem := by
  simp [step, h, hm]

end DynApproxIdx.Main.MachineLemmas

namespace DynApproxIdx.Main.SchedLib

open DynBrooks DynApproxIdx.Main.MachineLemmas
open DynApproxIdx.Main.RangeTree.RAM (Prim Block)

variable {w : ℕ}

/-! ### Basic memRun calculus -/

theorem memRun_nil (m : ℕ → BitVec w) : memRun ([] : List Instr) m = m := rfl

theorem memRun_cons (ins : Instr) (L : List Instr) (m : ℕ → BitVec w) :
    memRun (ins :: L) m = memRun L (memStep ins m) := rfl

theorem memRun_append (L1 L2 : List Instr) (m : ℕ → BitVec w) :
    memRun (L1 ++ L2) m = memRun L2 (memRun L1 m) := by
  simp [memRun, List.foldl_append]

theorem toNat_zero' : (0 : BitVec w).toNat = 0 := by
  first | rfl | simp

theorem ms_one_hit (i : ℕ) (m : ℕ → BitVec w) : memStep (Instr.one i) m i = 1 :=
  val_update_self m i 1
theorem ms_one_miss (i a : ℕ) (m : ℕ → BitVec w) (h : a ≠ i) :
    memStep (Instr.one i) m a = m a := val_update_ne m _ h
theorem ms_add_hit (i j k : ℕ) (m : ℕ → BitVec w) :
    memStep (Instr.add i j k) m i = m j + m k := val_update_self m i _
theorem ms_add_miss (i j k a : ℕ) (m : ℕ → BitVec w) (h : a ≠ i) :
    memStep (Instr.add i j k) m a = m a := val_update_ne m _ h
theorem ms_sub_hit (i j k : ℕ) (m : ℕ → BitVec w) :
    memStep (Instr.sub i j k) m i = m j - m k := val_update_self m i _
theorem ms_sub_miss (i j k a : ℕ) (m : ℕ → BitVec w) (h : a ≠ i) :
    memStep (Instr.sub i j k) m a = m a := val_update_ne m _ h
theorem ms_mul_hit (i j k : ℕ) (m : ℕ → BitVec w) :
    memStep (Instr.mul i j k) m i = m j * m k := val_update_self m i _
theorem ms_mul_miss (i j k a : ℕ) (m : ℕ → BitVec w) (h : a ≠ i) :
    memStep (Instr.mul i j k) m a = m a := val_update_ne m _ h
theorem ms_store_hit (i j : ℕ) (m : ℕ → BitVec w) :
    memStep (Instr.store i j) m (m i).toNat = m j := val_update_self m _ _
theorem ms_store_miss (i j a : ℕ) (m : ℕ → BitVec w) (h : a ≠ (m i).toNat) :
    memStep (Instr.store i j) m a = m a := val_update_ne m _ h

/-! ### Frame safety of straight-line lists -/

/-- One instruction leaves every cell `≥ 128` outside slot `k` unchanged. -/
def SafeStep (k : ℕ) (ins : Instr) (m : ℕ → BitVec w) : Prop :=
  ∀ a, 128 ≤ a → ¬ NativeDyadicScheduler.inSlot k a → memStep ins m a = m a

def SafeRun (k : ℕ) : List Instr → (ℕ → BitVec w) → Prop
  | [], _ => True
  | ins :: L, m => SafeStep k ins m ∧ SafeRun k L (memStep ins m)

theorem safeRun_frame (k : ℕ) : ∀ (L : List Instr) (m : ℕ → BitVec w), SafeRun k L m →
    ∀ a, 128 ≤ a → ¬ NativeDyadicScheduler.inSlot k a → memRun L m a = m a := by
  intro L
  induction L with
  | nil => intro m _ a _ _; rfl
  | cons ins L ih =>
    intro m h a ha hs
    rw [memRun_cons, ih _ h.2 a ha hs]
    exact h.1 a ha hs

theorem safeRun_take (k : ℕ) : ∀ (L : List Instr) (m : ℕ → BitVec w) (t : ℕ),
    SafeRun k L m → SafeRun k (L.take t) m := by
  intro L
  induction L with
  | nil => intro m t _; simp [SafeRun]
  | cons ins L ih =>
    intro m t h
    cases t with
    | zero => simp [SafeRun]
    | succ t =>
      simp only [List.take_succ_cons, SafeRun]
      exact ⟨h.1, ih _ t h.2⟩

theorem safeRun_append (k : ℕ) : ∀ (L1 L2 : List Instr) (m : ℕ → BitVec w),
    SafeRun k L1 m → SafeRun k L2 (memRun L1 m) → SafeRun k (L1 ++ L2) m := by
  intro L1
  induction L1 with
  | nil => intro L2 m _ h; simpa [memRun] using h
  | cons ins L1 ih =>
    intro L2 m h1 h2
    show SafeStep k ins m ∧ SafeRun k (L1 ++ L2) (memStep ins m)
    exact ⟨h1.1, ih L2 _ h1.2 (by simpa [memRun_cons] using h2)⟩

/-- Instructions that write only one fixed register cell below 128. -/
def RegIns (w : ℕ) (ins : Instr) : Prop :=
  ∃ i, i < 128 ∧ ∀ m : ℕ → BitVec w, ∃ v, memStep ins m = Function.update m i v

theorem safeStep_of_reg (k : ℕ) (ins : Instr) (h : RegIns w ins) (m : ℕ → BitVec w) :
    SafeStep k ins m := by
  obtain ⟨i, hi, hv⟩ := h
  obtain ⟨v, hv⟩ := hv m
  intro a ha _
  rw [hv, Function.update_apply, if_neg (by omega)]

theorem safeRun_of_reg (k : ℕ) : ∀ (L : List Instr), (∀ ins ∈ L, RegIns w ins) →
    ∀ m : ℕ → BitVec w, SafeRun k L m := by
  intro L
  induction L with
  | nil => intro _ m; simp [SafeRun]
  | cons ins L ih =>
    intro h m
    exact ⟨safeStep_of_reg k ins (h ins (by simp)) m,
      ih (fun x hx => h x (by simp [hx])) _⟩

theorem safeStep_store (k i j : ℕ) (m : ℕ → BitVec w)
    (h : (m i).toNat < 128 ∨ NativeDyadicScheduler.inSlot k (m i).toNat) :
    SafeStep k (Instr.store i j) m := by
  intro a ha hs
  show Function.update m (m i).toNat (m j) a = m a
  rw [Function.update_apply, if_neg]
  intro e
  rcases h with h | h
  · omega
  · exact hs (by rw [e]; exact h)

/-! ### Input/output preservation and the run of a straight list -/

theorem step_straight_io (P : Program) (ω : ℕ → BitVec w) (c : Config w) (ins : Instr)
    (h : P[c.pc]? = some ins) (hs : IsStraight ins) :
    (step P ω c).input = c.input ∧ (step P ω c).output = c.output ∧
      (step P ω c).coinPos = c.coinPos := by
  cases ins <;> simp_all [IsStraight, step, Config.assign]

theorem at_tail {P : Program} {base : ℕ} {ins : Instr} {L : List Instr}
    (h : MachineLemmas.At P base (ins :: L)) : MachineLemmas.At P (base+1) L := by
  intro i hi
  have := h (i+1) (by simpa using Nat.succ_lt_succ hi)
  rw [show base+1+i=base+(i+1) by omega]
  simpa using this

theorem at_take {P : Program} {base : ℕ} {L : List Instr} (h : MachineLemmas.At P base L)
    (t : ℕ) : MachineLemmas.At P base (L.take t) := by
  intro i hi
  have hi' : i < L.length := by simp at hi; omega
  have := h i hi'
  simpa using this

theorem run_straight_io (P : Program) (ω : ℕ → BitVec w) :
    ∀ (L : List Instr) (base : ℕ) (c : Config w), MachineLemmas.At P base L →
      (∀ ins ∈ L, IsStraight ins) → c.pc = base →
      (run P ω c L.length).input = c.input ∧ (run P ω c L.length).output = c.output ∧
      (run P ω c L.length).coinPos = c.coinPos := by
  intro L
  induction L with
  | nil => intro base c _ _ _; exact ⟨rfl, rfl, rfl⟩
  | cons ins L ih =>
    intro base c hAt hS hpc
    have h0 : P[c.pc]? = some ins := by
      have := hAt 0 (by simp)
      simpa [hpc] using this
    obtain ⟨hp, _⟩ := step_straight P ω c ins h0 (hS ins (by simp))
    obtain ⟨e1, e2, e3⟩ := step_straight_io P ω c ins h0 (hS ins (by simp))
    obtain ⟨i1, i2, i3⟩ := ih (base+1) (step P ω c) (at_tail hAt)
      (fun x hx => hS x (by simp [hx])) (by rw [hp, hpc])
    rw [List.length_cons, run_succ]
    exact ⟨i1.trans e1, i2.trans e2, i3.trans e3⟩

/-! ### Space: at most one new nonzero cell per straight instruction -/

theorem memStep_eq_update (ins : Instr) (m : ℕ → BitVec w) (hs : IsStraight ins) :
    ∃ x v, memStep ins m = Function.update m x v := by
  cases ins <;> first | exact ⟨_, _, rfl⟩ | exact hs.elim

theorem nz_update (m : ℕ → BitVec w) (x : ℕ) (v : BitVec w) :
    {a | Function.update m x v a ≠ 0} ⊆ insert x {a | m a ≠ 0} := by
  intro a ha
  by_cases h : a = x
  · exact Or.inl h
  · right
    have : Function.update m x v a = m a := val_update_ne m v h
    simpa [this] using ha

theorem memRun_encard : ∀ (L : List Instr) (m : ℕ → BitVec w), (∀ ins ∈ L, IsStraight ins) →
    {a | memRun L m a ≠ 0}.encard ≤ {a | m a ≠ 0}.encard + (L.length : ℕ∞) := by
  intro L
  induction L with
  | nil => intro m _; simp [memRun]
  | cons ins L ih =>
    intro m hS
    obtain ⟨x, v, hv⟩ := memStep_eq_update ins m (hS ins (by simp))
    have h1 := ih (memStep ins m) (fun y hy => hS y (by simp [hy]))
    have h2 : {a | memStep ins m a ≠ 0}.encard ≤ {a | m a ≠ 0}.encard + 1 := by
      calc {a | memStep ins m a ≠ 0}.encard
          ≤ (insert x {a | m a ≠ 0}).encard := by
            rw [hv]; exact Set.encard_le_encard (nz_update m x v)
        _ ≤ {a | m a ≠ 0}.encard + 1 := Set.encard_insert_le _ _
    rw [memRun_cons]
    calc {a | memRun L (memStep ins m) a ≠ 0}.encard
        ≤ {a | memStep ins m a ≠ 0}.encard + (L.length : ℕ∞) := h1
      _ ≤ ({a | m a ≠ 0}.encard + 1) + (L.length : ℕ∞) := by gcongr
      _ = {a | m a ≠ 0}.encard + ((ins :: L).length : ℕ∞) := by
          simp only [List.length_cons]; push_cast; ring

/-! ### The generic straight-line fragment theorem -/

theorem fragRun_intro (P : Program) (ω : ℕ → BitVec w) (s : Config w)
    (exit k budget cost : ℕ) (post : Config w → Prop) (hc : cost ≤ budget)
    (h1 : (run P ω s cost).pc = exit) (h2 : post (run P ω s cost))
    (h3 : ∀ t < cost, ¬ IsCompleted P (run P ω s t))
    (h4 : ∀ t ≤ cost, NativeDyadicScheduler.Frame k s (run P ω s t) ∧
      usedCells (run P ω s t) ≤ usedCells s + (t : ℕ∞)) :
    NativeDyadicScheduler.FragmentRun P ω s exit k budget post := by
  unfold NativeDyadicScheduler.FragmentRun NativeDyadicScheduler.FragmentRunWith
  exact ⟨cost, hc, h1, h2, h3, h4⟩

theorem fragment_of_straight (P : Program) (ω : ℕ → BitVec w) (s : Config w) (L : List Instr)
    (pc k exit budget : ℕ) (hAt : MachineLemmas.At P pc L) (hS : ∀ ins ∈ L, IsStraight ins)
    (hpc : s.pc = pc) (hsafe : SafeRun k L s.mem) (hexit : exit = pc + L.length)
    (hb : L.length ≤ budget) (post : Config w → Prop)
    (hpost : ∀ z : Config w, z.mem = memRun L s.mem → post z) :
    NativeDyadicScheduler.FragmentRun P ω s exit k budget post := by
  subst hexit
  obtain ⟨hpc1, hmem1⟩ := run_straight P ω L pc s hAt hS hpc
  refine fragRun_intro P ω s _ k budget L.length post hb hpc1 (hpost _ hmem1) ?_ ?_
  · intro t ht hc
    obtain ⟨⟨i, hi⟩, _⟩ := hc
    have hS1 : ∀ ins ∈ L.take t, IsStraight ins := fun ins h => hS ins (List.mem_of_mem_take h)
    obtain ⟨hp, _⟩ := run_straight P ω (L.take t) pc s (at_take hAt t) hS1 hpc
    have hlen : (L.take t).length = t := by simp; omega
    rw [hlen] at hp
    have hget := hAt t ht
    rw [hp, hget] at hi
    have h3 := hS L[t] (List.getElem_mem ht)
    rw [Option.some.inj hi] at h3
    exact h3
  · intro t ht
    have hS1 : ∀ ins ∈ L.take t, IsStraight ins := fun ins h => hS ins (List.mem_of_mem_take h)
    have hlen : (L.take t).length = t := by simp; omega
    obtain ⟨_, hmem⟩ := run_straight P ω (L.take t) pc s (at_take hAt t) hS1 hpc
    obtain ⟨hin, hout, hcoin⟩ := run_straight_io P ω (L.take t) pc s (at_take hAt t) hS1 hpc
    rw [hlen] at hmem hin hout hcoin
    refine ⟨⟨hin, hout, hcoin, ?_⟩, ?_⟩
    · intro a ha hs
      rw [hmem]
      exact safeRun_frame k (L.take t) s.mem (safeRun_take k L s.mem t hsafe) a ha hs
    · show {a | (run P ω s t).mem a ≠ 0}.encard ≤ {a | s.mem a ≠ 0}.encard + (t : ℕ∞)
      rw [hmem]
      have := memRun_encard (L.take t) s.mem hS1
      rw [hlen] at this
      exact this

/-! ### Prim blocks -/

def primBlock (ps : List Prim) : Block :=
  ps.foldr (fun p b => Block.seq (Block.prim p) b) Block.skip

theorem primBlock_size (ps : List Prim) : (primBlock ps).size = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    show (Block.seq (Block.prim p) (primBlock ps)).size = (p :: ps).length
    simp only [Block.size, ih, List.length_cons]
    omega

theorem primBlock_code (ps : List Prim) : ∀ pc, (primBlock ps).code pc = ps.map Prim.instr := by
  induction ps with
  | nil => intro pc; rfl
  | cons p ps ih =>
    intro pc
    show (Block.seq (Block.prim p) (primBlock ps)).code pc = (p :: ps).map Prim.instr
    simp only [Block.code, Block.size, ih, List.map_cons]
    rfl

theorem at_conv {P : Program} {pc : ℕ} {L : List Instr}
    (h : DynApproxIdx.Main.RangeTree.RAM.At P pc L) : MachineLemmas.At P pc L := by
  intro i hi
  rw [h i hi]
  exact List.getElem?_eq_getElem hi

/-- Primitives with a register destination below 128 (no store, read, write). -/
def PrimReg : Prim → Prop
  | .one d => d < 128
  | .copy d _ => d < 128
  | .add d _ _ => d < 128
  | .sub d _ _ => d < 128
  | .mul d _ _ => d < 128
  | .div d _ _ => d < 128
  | .mod d _ _ => d < 128
  | .shift d _ _ => d < 128
  | .load d _ => d < 128
  | _ => False

def PrimStr : Prim → Prop
  | .read _ => False
  | .write _ => False
  | _ => True

theorem primStr_of_reg (p : Prim) (h : PrimReg p) : PrimStr p := by
  cases p <;> first | exact trivial | exact h.elim

theorem isStraight_instr (p : Prim) (h : PrimStr p) : IsStraight p.instr := by
  cases p <;> first | exact trivial | exact h.elim

theorem regIns_of_primReg (p : Prim) (h : PrimReg p) : RegIns w p.instr := by
  cases p <;> first | exact h.elim | exact ⟨_, h, fun m => ⟨_, rfl⟩⟩

theorem regList (ps : List Prim) (h : ∀ p ∈ ps, PrimReg p) :
    ∀ ins ∈ ps.map Prim.instr, RegIns w ins := by
  intro ins hins
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hins
  exact regIns_of_primReg p (h p hp)

theorem strList (ps : List Prim) (h : ∀ p ∈ ps, PrimStr p) :
    ∀ ins ∈ ps.map Prim.instr, IsStraight ins := by
  intro ins hins
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hins
  exact isStraight_instr p (h p hp)

end DynApproxIdx.Main.SchedLib

namespace DynApproxIdx.Main.SchedLib

open DynBrooks DynApproxIdx.Main.MachineLemmas
open DynApproxIdx.Main.RangeTree.RAM (Prim Block)

variable {w : ℕ}

/-- Constant builder with structural fuel: `constF r f n` leaves `n` in register `r`
(scratch register `r+1`), correct whenever `n < 2^f`. -/
def constF (r : ℕ) : ℕ → ℕ → List Prim
  | 0, _ => [Prim.sub r r r]
  | f+1, n =>
    if n < 2 then (if n = 0 then [Prim.sub r r r] else [Prim.one r])
    else constF r f (n / 2) ++ [Prim.add r r r] ++
      (if n % 2 = 1 then [Prim.one (r+1), Prim.add r r (r+1)] else [])

theorem constF_zero_fuel (r n : ℕ) : constF r 0 n = [Prim.sub r r r] := rfl

theorem constF_small0 (r f : ℕ) : constF r (f+1) 0 = [Prim.sub r r r] := by
  simp [constF]

theorem constF_small1 (r f : ℕ) : constF r (f+1) 1 = [Prim.one r] := by
  simp [constF]

theorem constF_big (r f n : ℕ) (h : ¬ n < 2) :
    constF r (f+1) n = constF r f (n / 2) ++ [Prim.add r r r] ++
      (if n % 2 = 1 then [Prim.one (r+1), Prim.add r r (r+1)] else []) := by
  simp only [constF]
  rw [if_neg h]

theorem spec_sub (r : ℕ) (m : ℕ → BitVec w) :
    (memRun ([Prim.sub r r r].map Prim.instr) m r).toNat = 0 ∧
    ∀ a, a ≠ r → a ≠ r + 1 → memRun ([Prim.sub r r r].map Prim.instr) m a = m a := by
  have e : memRun ([Prim.sub r r r].map Prim.instr) m = Function.update m r (m r - m r) := rfl
  rw [e]
  refine ⟨?_, fun a h1 _ => val_update_ne m _ h1⟩
  rw [val_update_self]
  have h0 : m r - m r = 0 := by first | exact BitVec.sub_self _ | simp
  rw [h0]
  exact toNat_zero'

theorem spec_sub_eq (r : ℕ) (m : ℕ → BitVec w) :
    memRun ([Prim.sub r r r].map Prim.instr) m r = 0 := by
  have e : memRun ([Prim.sub r r r].map Prim.instr) m = Function.update m r (m r - m r) := rfl
  rw [e, val_update_self]
  first | exact BitVec.sub_self _ | simp

theorem spec_one (r : ℕ) (hw : 1 < 2 ^ w) (m : ℕ → BitVec w) :
    (memRun ([Prim.one r].map Prim.instr) m r).toNat = 1 ∧
    ∀ a, a ≠ r → a ≠ r + 1 → memRun ([Prim.one r].map Prim.instr) m a = m a := by
  have e : memRun ([Prim.one r].map Prim.instr) m = Function.update m r 1 := rfl
  rw [e]
  refine ⟨?_, fun a h1 _ => val_update_ne m _ h1⟩
  rw [val_update_self]
  exact toNat_one hw

theorem constF_spec (r : ℕ) (hw : 1 < 2 ^ w) :
    ∀ (f n : ℕ) (m : ℕ → BitVec w), n < 2 ^ f → n < 2 ^ w →
      (memRun ((constF r f n).map Prim.instr) m r).toNat = n ∧
      ∀ a, a ≠ r → a ≠ r + 1 → memRun ((constF r f n).map Prim.instr) m a = m a := by
  intro f
  induction f with
  | zero =>
    intro n m hn _
    have h0 : n = 0 := by simpa using hn
    subst h0
    rw [constF_zero_fuel]
    exact spec_sub r m
  | succ f ih =>
    intro n m hn hnw
    by_cases h1 : n < 2
    · by_cases h0 : n = 0
      · subst h0
        rw [constF_small0]
        exact spec_sub r m
      · have hn1 : n = 1 := by omega
        subst hn1
        rw [constF_small1]
        exact spec_one r hw m
    · have h2 : 2 ≤ n := by omega
      have hpow : 2 ^ (f+1) = 2 * 2 ^ f := by ring
      have hlt : n / 2 < 2 ^ f := by omega
      obtain ⟨hv1, hf1⟩ := ih (n / 2) m hlt (by omega)
      rw [constF_big r f n h1, List.map_append, List.map_append, memRun_append, memRun_append]
      generalize memRun ((constF r f (n / 2)).map Prim.instr) m = m1 at hv1 hf1 ⊢
      have eadd : memRun ([Prim.add r r r].map Prim.instr) m1
          = Function.update m1 r (m1 r + m1 r) := rfl
      have hs : (m1 r + m1 r).toNat = n / 2 + n / 2 :=
        by rw [toNat_add_of_lt (m1 r) (m1 r) (by rw [hv1]; omega), hv1]
      rw [eadd]
      have hm2r : Function.update m1 r (m1 r + m1 r) r = m1 r + m1 r := val_update_self _ _ _
      have hm2f : ∀ a, a ≠ r → Function.update m1 r (m1 r + m1 r) a = m1 a :=
        fun a h => val_update_ne _ _ h
      generalize Function.update m1 r (m1 r + m1 r) = m2 at hm2r hm2f ⊢
      by_cases hp : n % 2 = 1
      · rw [if_pos hp]
        have eone : memRun ([Prim.one (r+1), Prim.add r r (r+1)].map Prim.instr) m2 =
            Function.update (Function.update m2 (r+1) 1) r
              (Function.update m2 (r+1) 1 r + Function.update m2 (r+1) 1 (r+1)) := rfl
        rw [eone]
        have hx : Function.update m2 (r+1) 1 r = m1 r + m1 r := by
          rw [val_update_ne m2 _ (by omega : r ≠ r + 1)]; exact hm2r
        have hy : Function.update m2 (r+1) 1 (r+1) = 1 := val_update_self m2 (r+1) 1
        rw [hx, hy]
        have hs1 : (m1 r + m1 r + 1).toNat = n := by
          rw [toNat_add_of_lt (m1 r + m1 r) 1 (by rw [hs, toNat_one hw]; omega), hs, toNat_one hw]
          omega
        refine ⟨?_, ?_⟩
        · rw [val_update_self]; exact hs1
        · intro a h1' h2'
          rw [val_update_ne _ _ h1', val_update_ne _ _ h2', hm2f a h1']
          exact hf1 a h1' h2'
      · rw [if_neg hp]
        refine ⟨?_, ?_⟩
        · show (m2 r).toNat = n
          rw [hm2r, hs]; omega
        · intro a h1' h2'
          show m2 a = _
          rw [hm2f a h1']; exact hf1 a h1' h2'

theorem constF_forms (r : ℕ) : ∀ (f n : ℕ) (p : Prim), p ∈ constF r f n →
    (p = Prim.sub r r r ∨ p = Prim.one r ∨ p = Prim.add r r r ∨ p = Prim.one (r+1) ∨
      p = Prim.add r r (r+1)) := by
  intro f
  induction f with
  | zero =>
    intro n p hp
    rw [constF_zero_fuel] at hp
    exact Or.inl (List.mem_singleton.mp hp)
  | succ f ih =>
    intro n p hp
    by_cases h1 : n < 2
    · by_cases h0 : n = 0
      · subst h0
        rw [constF_small0] at hp
        exact Or.inl (List.mem_singleton.mp hp)
      · have hn1 : n = 1 := by omega
        subst hn1
        rw [constF_small1] at hp
        exact Or.inr (Or.inl (List.mem_singleton.mp hp))
    · rw [constF_big r f n h1] at hp
      rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_append.mp hp with hp | hp
        · exact ih _ _ hp
        · exact Or.inr (Or.inr (Or.inl (List.mem_singleton.mp hp)))
      · by_cases h2 : n % 2 = 1
        · rw [if_pos h2] at hp
          simp at hp
          rcases hp with hp | hp
          · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr hp)))
        · rw [if_neg h2] at hp
          simp at hp

theorem constF_reg (r : ℕ) (hr : r + 1 < 128) :
    ∀ (f n : ℕ) (p : Prim), p ∈ constF r f n → PrimReg p := by
  intro f n p hp
  rcases constF_forms r f n p hp with h | h | h | h | h <;> subst h <;>
    first | (simp [PrimReg]; done) | (simp [PrimReg]; omega)

end DynApproxIdx.Main.SchedLib

namespace DynApproxIdx.Main.SchedLib

open DynBrooks DynApproxIdx.Main.MachineLemmas
open DynApproxIdx.Main.RangeTree.RAM (Prim Block)

variable {w : ℕ}

/-! ### Pairing arithmetic for the fixed slot-header addresses -/

theorem pair_00 : Nat.pair 0 0 = 0 := by decide
theorem pair_08 : Nat.pair 0 8 = 64 := by decide
theorem pair_09 : Nat.pair 0 9 = 81 := by decide

theorem pair_k0 (k : ℕ) : Nat.pair k 0 = k * k + k := by
  simp [Nat.pair]

theorem pair_k_lt (k c : ℕ) (h : k < c) : Nat.pair k c = c * c + k := by
  unfold Nat.pair
  rw [if_pos h]

theorem addr_00 (k : ℕ) : NativeDyadicScheduler.addr k 0 0 = 128 + (k * k + k) := by
  unfold NativeDyadicScheduler.addr
  rw [pair_00, pair_k0]

theorem addr_08 (k : ℕ) (hk : k < 64) : NativeDyadicScheduler.addr k 0 8 = 4224 + k := by
  unfold NativeDyadicScheduler.addr
  rw [pair_08, pair_k_lt k 64 hk]
  omega

theorem addr_09 (k : ℕ) (hk : k < 81) : NativeDyadicScheduler.addr k 0 9 = 6689 + k := by
  unfold NativeDyadicScheduler.addr
  rw [pair_09, pair_k_lt k 81 hk]
  omega

theorem addr_ge (k f i : ℕ) : 128 ≤ NativeDyadicScheduler.addr k f i := by
  unfold NativeDyadicScheduler.addr
  omega

theorem addr_inj {k f i f' i' : ℕ}
    (h : NativeDyadicScheduler.addr k f i = NativeDyadicScheduler.addr k f' i') :
    f = f' ∧ i = i' := by
  unfold NativeDyadicScheduler.addr at h
  have h1 : Nat.pair k (Nat.pair f i) = Nat.pair k (Nat.pair f' i') := by omega
  have h2 := (Nat.pair_eq_pair.mp h1).2
  exact Nat.pair_eq_pair.mp h2

theorem inSlot_addr (k f i : ℕ) (hf : f ≤ 7) :
    NativeDyadicScheduler.inSlot k (NativeDyadicScheduler.addr k f i) :=
  ⟨f, hf, i, rfl⟩

theorem slot_le (ord : ℕ) : NativeDyadicScheduler.slot (0, ord) ≤ 49 := by
  have h : ord % 8 < 8 := Nat.mod_lt _ (by norm_num)
  unfold NativeDyadicScheduler.slot
  show Nat.pair 0 (ord % 8) ≤ 49
  generalize ord % 8 = j at h ⊢
  interval_cases j <;> first | decide | norm_num [Nat.pair]

theorem one_lt_pow_of_ge8 (hw : w ≥ 8) : 1 < 2 ^ w :=
  lt_of_lt_of_le (by norm_num : 1 < 2 ^ 8) (Nat.pow_le_pow_right (by norm_num) hw)

theorem fit_bounds (k addressBound : ℕ) (hk : k ≤ 49) (h9 : 9 < addressBound)
    (hfit : NativeDyadicScheduler.addressFits w k addressBound) :
    128 + (k * k + k) < 2 ^ w ∧ 4224 + k < 2 ^ w ∧ 6689 + k < 2 ^ w := by
  have hfit' : ∀ field ≤ 8, ∀ i < addressBound, NativeDyadicScheduler.addr k field i < 2 ^ w :=
    hfit
  have a0 := hfit' 0 (by norm_num) 0 (by omega)
  have a8 := hfit' 0 (by norm_num) 8 (by omega)
  have a9 := hfit' 0 (by norm_num) 9 (by omega)
  rw [addr_00] at a0
  rw [addr_08 k (by omega)] at a8
  rw [addr_09 k (by omega)] at a9
  exact ⟨a0, a8, a9⟩

/-! ### Address computation: r5 = addr k 0 0, r6 = addr k 0 8, r7 = addr k 0 9 -/

def addrPrims : List Prim :=
  constF 3 16 128 ++ [Prim.mul 5 0 0, Prim.add 5 5 0, Prim.add 5 5 3] ++
  constF 6 16 4224 ++ [Prim.add 6 6 0] ++
  constF 7 16 6689 ++ [Prim.add 7 7 0]

theorem stageB (mA : ℕ → BitVec w) (k : ℕ) (hmA0 : (mA 0).toNat = k)
    (hmA3 : (mA 3).toNat = 128) (h0 : 128 + (k * k + k) < 2 ^ w) :
    (memRun ([Prim.mul 5 0 0, Prim.add 5 5 0, Prim.add 5 5 3].map Prim.instr) mA 5).toNat
        = 128 + (k * k + k) ∧
    ∀ a, a ≠ 5 →
      memRun ([Prim.mul 5 0 0, Prim.add 5 5 0, Prim.add 5 5 3].map Prim.instr) mA a = mA a := by
  obtain ⟨m1, hm1⟩ : ∃ m1, m1 = memStep (Instr.mul 5 0 0) mA := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ m2, m2 = memStep (Instr.add 5 5 0) m1 := ⟨_, rfl⟩
  obtain ⟨m3, hm3⟩ : ∃ m3, m3 = memStep (Instr.add 5 5 3) m2 := ⟨_, rfl⟩
  have eB : memRun ([Prim.mul 5 0 0, Prim.add 5 5 0, Prim.add 5 5 3].map Prim.instr) mA = m3 := by
    rw [hm3, hm2, hm1]; rfl
  rw [eB]
  have e1 : m1 5 = mA 0 * mA 0 := by rw [hm1]; exact ms_mul_hit 5 0 0 mA
  have f1 : ∀ a, a ≠ 5 → m1 a = mA a := fun a h => by rw [hm1]; exact ms_mul_miss 5 0 0 a mA h
  have e2 : m2 5 = m1 5 + m1 0 := by rw [hm2]; exact ms_add_hit 5 5 0 m1
  have f2 : ∀ a, a ≠ 5 → m2 a = m1 a := fun a h => by rw [hm2]; exact ms_add_miss 5 5 0 a m1 h
  have e3 : m3 5 = m2 5 + m2 3 := by rw [hm3]; exact ms_add_hit 5 5 3 m2
  have f3 : ∀ a, a ≠ 5 → m3 a = m2 a := fun a h => by rw [hm3]; exact ms_add_miss 5 5 3 a m2 h
  refine ⟨?_, fun a h => by rw [f3 a h, f2 a h, f1 a h]⟩
  have t1 : (m1 5).toNat = k * k := by
    rw [e1, toNat_mul_of_lt (mA 0) (mA 0) (by rw [hmA0]; omega), hmA0]
  have t2 : (m2 5).toNat = k * k + k := by
    rw [e2, f1 0 (by omega), toNat_add_of_lt (m1 5) (mA 0) (by rw [t1, hmA0]; omega), t1, hmA0]
  rw [e3, f2 3 (by omega), f1 3 (by omega),
    toNat_add_of_lt (m2 5) (mA 3) (by rw [t2, hmA3]; omega), t2, hmA3]
  omega

theorem stageAdd (r : ℕ) (mC : ℕ → BitVec w) (c k : ℕ) (hr : (mC r).toNat = c)
    (hm0 : (mC 0).toNat = k) (hlt : c + k < 2 ^ w) :
    (memRun ([Prim.add r r 0].map Prim.instr) mC r).toNat = c + k ∧
    ∀ a, a ≠ r → memRun ([Prim.add r r 0].map Prim.instr) mC a = mC a := by
  have e : memRun ([Prim.add r r 0].map Prim.instr) mC = memStep (Instr.add r r 0) mC := rfl
  rw [e]
  refine ⟨?_, fun a h => ms_add_miss r r 0 a mC h⟩
  rw [ms_add_hit, toNat_add_of_lt (mC r) (mC 0) (by rw [hr, hm0]; exact hlt), hr, hm0]

theorem addrPrims_spec (hw : 1 < 2 ^ w) (m : ℕ → BitVec w) (k : ℕ) (hk : k ≤ 49)
    (hm0 : (m 0).toNat = k)
    (h0 : 128 + (k * k + k) < 2 ^ w) (h8 : 4224 + k < 2 ^ w) (h9 : 6689 + k < 2 ^ w) :
    (memRun (addrPrims.map Prim.instr) m 5).toNat = 128 + (k * k + k) ∧
    (memRun (addrPrims.map Prim.instr) m 6).toNat = 4224 + k ∧
    (memRun (addrPrims.map Prim.instr) m 7).toNat = 6689 + k ∧
    ∀ a, a ≠ 3 → a ≠ 4 → a ≠ 5 → a ≠ 6 → a ≠ 7 → a ≠ 8 →
      memRun (addrPrims.map Prim.instr) m a = m a := by
  unfold addrPrims
  simp only [List.map_append, memRun_append]
  obtain ⟨hA3, hAf⟩ := constF_spec 3 hw 16 128 m (by norm_num) (by omega)
  generalize memRun ((constF 3 16 128).map Prim.instr) m = mA at hA3 hAf ⊢
  have hmA0 : (mA 0).toNat = k := by rw [hAf 0 (by omega) (by omega)]; exact hm0
  obtain ⟨hB5, hBf⟩ := stageB mA k hmA0 hA3 h0
  generalize memRun ([Prim.mul 5 0 0, Prim.add 5 5 0, Prim.add 5 5 3].map Prim.instr) mA = mB
    at hB5 hBf ⊢
  have hmB0 : (mB 0).toNat = k := by rw [hBf 0 (by omega)]; exact hmA0
  obtain ⟨hC6, hCf⟩ := constF_spec 6 hw 16 4224 mB (by norm_num) (by omega)
  generalize memRun ((constF 6 16 4224).map Prim.instr) mB = mC at hC6 hCf ⊢
  have hmC0 : (mC 0).toNat = k := by rw [hCf 0 (by omega) (by omega)]; exact hmB0
  obtain ⟨hD6, hDf⟩ := stageAdd 6 mC 4224 k hC6 hmC0 h8
  generalize memRun ([Prim.add 6 6 0].map Prim.instr) mC = mD at hD6 hDf ⊢
  have hmD0 : (mD 0).toNat = k := by rw [hDf 0 (by omega)]; exact hmC0
  obtain ⟨hE7, hEf⟩ := constF_spec 7 hw 16 6689 mD (by norm_num) (by omega)
  generalize memRun ((constF 7 16 6689).map Prim.instr) mD = mE at hE7 hEf ⊢
  have hmE0 : (mE 0).toNat = k := by rw [hEf 0 (by omega) (by omega)]; exact hmD0
  obtain ⟨hF7, hFf⟩ := stageAdd 7 mE 6689 k hE7 hmE0 h9
  generalize memRun ([Prim.add 7 7 0].map Prim.instr) mE = mF at hF7 hFf ⊢
  refine ⟨?_, ?_, hF7, ?_⟩
  · rw [hFf 5 (by omega), hEf 5 (by omega) (by omega), hDf 5 (by omega),
      hCf 5 (by omega) (by omega)]
    exact hB5
  · rw [hFf 6 (by omega), hEf 6 (by omega) (by omega)]
    exact hD6
  · intro a h3 h4 h5 h6 h7 h8'
    rw [hFf a h7, hEf a h7 h8', hDf a h6, hCf a h6 h7, hBf a h5, hAf a h3 h4]

/-! ### Three stores to three distinct in-slot addresses -/

theorem stores3 (m : ℕ → BitVec w) (pa pb pc va vb vc A B C k : ℕ)
    (hpa : (m pa).toNat = A) (hpb : (m pb).toNat = B) (hpc : (m pc).toNat = C)
    (hpa' : pa < 128) (hpb' : pb < 128) (hpc' : pc < 128)
    (hva : va < 128) (hvb : vb < 128) (hvc : vc < 128)
    (hA : 128 ≤ A) (hB : 128 ≤ B) (hC : 128 ≤ C)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (sA : NativeDyadicScheduler.inSlot k A) (sB : NativeDyadicScheduler.inSlot k B)
    (sC : NativeDyadicScheduler.inSlot k C) :
    SafeRun k [Instr.store pa va, Instr.store pb vb, Instr.store pc vc] m ∧
    memRun [Instr.store pa va, Instr.store pb vb, Instr.store pc vc] m A = m va ∧
    memRun [Instr.store pa va, Instr.store pb vb, Instr.store pc vc] m B = m vb ∧
    memRun [Instr.store pa va, Instr.store pb vb, Instr.store pc vc] m C = m vc ∧
    ∀ a, a ≠ A → a ≠ B → a ≠ C →
      memRun [Instr.store pa va, Instr.store pb vb, Instr.store pc vc] m a = m a := by
  obtain ⟨m1, hm1⟩ : ∃ m1, m1 = memStep (Instr.store pa va) m := ⟨_, rfl⟩
  have s1 : m1 = Function.update m A (m va) := by
    rw [hm1]
    show Function.update m (m pa).toNat (m va) = _
    rw [hpa]
  have m1_pb : m1 pb = m pb := by rw [s1]; exact val_update_ne m _ (by omega)
  have m1_pc : m1 pc = m pc := by rw [s1]; exact val_update_ne m _ (by omega)
  have m1_vb : m1 vb = m vb := by rw [s1]; exact val_update_ne m _ (by omega)
  have m1_vc : m1 vc = m vc := by rw [s1]; exact val_update_ne m _ (by omega)
  obtain ⟨m2, hm2⟩ : ∃ m2, m2 = memStep (Instr.store pb vb) m1 := ⟨_, rfl⟩
  have s2 : m2 = Function.update m1 B (m vb) := by
    rw [hm2]
    show Function.update m1 (m1 pb).toNat (m1 vb) = _
    rw [m1_pb, m1_vb, hpb]
  have m2_pc : m2 pc = m pc := by
    rw [s2, val_update_ne m1 _ (by omega : pc ≠ B)]; exact m1_pc
  have m2_vc : m2 vc = m vc := by
    rw [s2, val_update_ne m1 _ (by omega : vc ≠ B)]; exact m1_vc
  obtain ⟨m3, hm3⟩ : ∃ m3, m3 = memStep (Instr.store pc vc) m2 := ⟨_, rfl⟩
  have s3 : m3 = Function.update m2 C (m vc) := by
    rw [hm3]
    show Function.update m2 (m2 pc).toNat (m2 vc) = _
    rw [m2_pc, m2_vc, hpc]
  have eR : memRun [Instr.store pa va, Instr.store pb vb, Instr.store pc vc] m = m3 := by
    rw [hm3, hm2, hm1]; rfl
  have sf1 : SafeStep k (Instr.store pa va) m :=
    safeStep_store k pa va m (Or.inr (by rw [hpa]; exact sA))
  have sf2 : SafeStep k (Instr.store pb vb) m1 :=
    safeStep_store k pb vb m1 (Or.inr (by rw [m1_pb, hpb]; exact sB))
  have sf3 : SafeStep k (Instr.store pc vc) m2 :=
    safeStep_store k pc vc m2 (Or.inr (by rw [m2_pc, hpc]; exact sC))
  have hSafe : SafeRun k [Instr.store pa va, Instr.store pb vb, Instr.store pc vc] m := by
    show SafeStep k (Instr.store pa va) m ∧
      SafeStep k (Instr.store pb vb) (memStep (Instr.store pa va) m) ∧
      SafeStep k (Instr.store pc vc) (memStep (Instr.store pb vb) (memStep (Instr.store pa va) m))
        ∧ True
    rw [← hm1, ← hm2]
    exact ⟨sf1, sf2, sf3, trivial⟩
  have fA : m3 A = m va := by
    rw [s3, val_update_ne m2 _ hAC, s2, val_update_ne m1 _ hAB, s1]
    exact val_update_self m A _
  have fB : m3 B = m vb := by
    rw [s3, val_update_ne m2 _ hBC, s2]
    exact val_update_self m1 B _
  have fC : m3 C = m vc := by
    rw [s3]
    exact val_update_self m2 C _
  have fo : ∀ a, a ≠ A → a ≠ B → a ≠ C → m3 a = m a := by
    intro a h1 h2 h3
    rw [s3, val_update_ne m2 _ h3, s2, val_update_ne m1 _ h2, s1, val_update_ne m _ h1]
  rw [eR]
  exact ⟨hSafe, fA, fB, fC, fo⟩

theorem store1 (m : ℕ → BitVec w) (p v A k : ℕ) (hp : (m p).toNat = A) (hp' : p < 128)
    (hv : v < 128) (hA : 128 ≤ A) (sA : NativeDyadicScheduler.inSlot k A) :
    SafeRun k [Instr.store p v] m ∧ memRun [Instr.store p v] m A = m v ∧
    ∀ a, a ≠ A → memRun [Instr.store p v] m a = m a := by
  have e : memRun [Instr.store p v] m = Function.update m A (m v) := by
    show Function.update m (m p).toNat (m v) = _
    rw [hp]
  have sf : SafeStep k (Instr.store p v) m :=
    safeStep_store k p v m (Or.inr (by rw [hp]; exact sA))
  refine ⟨?_, ?_, ?_⟩
  · show SafeStep k (Instr.store p v) m ∧ True
    exact ⟨sf, trivial⟩
  · rw [e]; exact val_update_self m A _
  · intro a h; rw [e]; exact val_update_ne m _ h

end DynApproxIdx.Main.SchedLib

namespace DynApproxIdx.Main.SchedLib

open DynBrooks DynApproxIdx.Main.MachineLemmas
open DynApproxIdx.Main.RangeTree.RAM (Prim Block State Exec view put)

variable {w : ℕ}

/-! ## Frame algebra -/

theorem frame_refl (k : ℕ) (c : Config w) : NativeDyadicScheduler.Frame k c c :=
  ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩

theorem frame_trans {k : ℕ} {a b c : Config w}
    (h1 : NativeDyadicScheduler.Frame k a b) (h2 : NativeDyadicScheduler.Frame k b c) :
    NativeDyadicScheduler.Frame k a c := by
  obtain ⟨i1, o1, c1, m1⟩ := h1
  obtain ⟨i2, o2, c2, m2⟩ := h2
  exact ⟨i2.trans i1, o2.trans o1, c2.trans c1,
    fun x hx hs => (m2 x hx hs).trans (m1 x hx hs)⟩

/-! ## Run arithmetic -/

theorem run_add' (P : Program) (ω : ℕ → BitVec w) (c : Config w) (m n : ℕ) :
    run P ω c (m + n) = run P ω (run P ω c m) n := by
  rw [Nat.add_comm]; exact run_add_glue P ω c n m

theorem run_succ_right (P : Program) (ω : ℕ → BitVec w) (c : Config w) (t : ℕ) :
    run P ω c (t + 1) = step P ω (run P ω c t) := by
  simp only [run]; exact Function.iterate_succ_apply' _ _ _

theorem run_one_then (P : Program) (ω : ℕ → BitVec w) (c : Config w) (n : ℕ) :
    run P ω c (1 + n) = run P ω (step P ω c) n := by
  rw [show 1 + n = n + 1 from Nat.add_comm 1 n]
  exact run_succ P ω c n

/-! ## Control-flow steps -/

theorem step_bltz_true (P : Program) (ω : ℕ → BitVec w) (c : Config w) {i l : ℕ}
    (h : P[c.pc]? = some (Instr.bltz i l)) (hm : (c.mem i).msb = true) :
    step P ω c = { c with pc := l } := by
  simp [step, h, hm]

theorem step_bltz_false (P : Program) (ω : ℕ → BitVec w) (c : Config w) {i l : ℕ}
    (h : P[c.pc]? = some (Instr.bltz i l)) (hm : (c.mem i).msb = false) :
    step P ω c = { c with pc := c.pc + 1 } := by
  simp [step, h, hm]

theorem step_jmp (P : Program) (ω : ℕ → BitVec w) (c : Config w) {l : ℕ}
    (h : P[c.pc]? = some (Instr.jmp l)) : step P ω c = { c with pc := l } := by
  simp [step, h]

/-- A configuration step that only changes the program counter is a frame step. -/
theorem frame_pc {k : ℕ} (c : Config w) (l : ℕ) :
    NativeDyadicScheduler.Frame k c { c with pc := l } :=
  ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩

/-! ## Code and index lemmas for blocks -/

theorem code_length : ∀ (b : Block) (pc : ℕ), (b.code pc).length = b.size := by
  intro b
  induction b with
  | skip => intro pc; rfl
  | prim op => intro pc; rfl
  | seq x y ihx ihy =>
    intro pc
    simp only [Block.code, Block.size, List.length_append, ihx, ihy]
  | branch r x y ihx ihy =>
    intro pc
    simp only [Block.code, Block.size, List.length_append, List.length_cons, List.length_nil,
      ihx, ihy]
    try omega
  | loop r body ih =>
    intro pc
    simp only [Block.code, Block.size, List.length_append, List.length_cons, List.length_nil, ih]
    try omega

theorem rat_left {P : Program} {pc : ℕ} {A B : Program}
    (h : DynApproxIdx.Main.RangeTree.RAM.At P pc (A ++ B)) :
    DynApproxIdx.Main.RangeTree.RAM.At P pc A := by
  intro i hi
  have := h i (by rw [List.length_append]; omega)
  rw [this]
  exact List.getElem?_append_left hi

theorem rat_right {P : Program} {pc : ℕ} {A B : Program}
    (h : DynApproxIdx.Main.RangeTree.RAM.At P pc (A ++ B)) :
    DynApproxIdx.Main.RangeTree.RAM.At P (pc + A.length) B := by
  intro i hi
  have := h (A.length + i) (by rw [List.length_append]; omega)
  rw [show pc + A.length + i = pc + (A.length + i) by omega, this]
  rw [List.getElem?_append_right (by omega)]
  simp

theorem rat_head {P : Program} {pc : ℕ} {ins : Instr} {B : Program}
    (h : DynApproxIdx.Main.RangeTree.RAM.At P pc (ins :: B)) : P[pc]? = some ins := by
  have := h 0 (by simp)
  simpa using this

theorem rat_tail {P : Program} {pc : ℕ} {ins : Instr} {L : Program}
    (h : DynApproxIdx.Main.RangeTree.RAM.At P pc (ins :: L)) :
    DynApproxIdx.Main.RangeTree.RAM.At P (pc + 1) L := by
  intro i hi
  have := h (i + 1) (by simp; omega)
  rw [show pc + 1 + i = pc + (i + 1) by omega, this]
  simp

/-! ## Evaluation of non-IO primitives -/

def PrimSafe (k : ℕ) : Prim → State w → Prop
  | .one d, _ => d < 128
  | .copy d _, _ => d < 128
  | .add d _ _, _ => d < 128
  | .sub d _ _, _ => d < 128
  | .mul d _ _, _ => d < 128
  | .div d _ _, _ => d < 128
  | .mod d _ _, _ => d < 128
  | .shift d _ _, _ => d < 128
  | .load d _, _ => d < 128
  | .store p _, s => (s.mem p).toNat < 128 ∨ NativeDyadicScheduler.inSlot k (s.mem p).toNat
  | .read _, _ => False
  | .write _, _ => False

theorem eval_eq (op : Prim) (h : PrimStr op) (s : State w) :
    op.eval s = some ⟨memStep op.instr s.mem, s.input, s.output⟩ := by
  cases op <;> first | rfl | exact h.elim | simp [Prim.eval, put, Prim.instr, memStep]

theorem primStr_of_safe (k : ℕ) (op : Prim) (s : State w) (h : PrimSafe k op s) : PrimStr op := by
  cases op <;> first | exact trivial | exact h.elim

theorem safeStep_of_primSafe (k : ℕ) (op : Prim) (s : State w) (h : PrimSafe k op s) :
    SafeStep k op.instr s.mem := by
  cases op <;> first
    | (apply safeStep_of_reg; apply regIns_of_primReg; exact h)
    | exact safeStep_store k _ _ _ h
    | exact h.elim

/-! ## The safe big-step semantics -/

inductive SExec (w k : ℕ) : Block → State w → ℕ → State w → Prop where
  | skip (s : State w) : SExec w k Block.skip s 0 s
  | prim {op : Prim} {s t : State w} (safe : PrimSafe k op s) (ok : op.eval s = some t) :
      SExec w k (Block.prim op) s 1 t
  | seq {x y : Block} {s u t : State w} {m n : ℕ}
      (left : SExec w k x s m u) (right : SExec w k y u n t) :
      SExec w k (Block.seq x y) s (m + n) t
  | yes {r : ℕ} {x y : Block} {s t : State w} {n : ℕ} (test : (s.mem r).msb = true)
      (next : SExec w k x s n t) : SExec w k (Block.branch r x y) s (1 + n) t
  | no {r : ℕ} {x y : Block} {s t : State w} {n : ℕ} (test : (s.mem r).msb = false)
      (next : SExec w k y s n t) : SExec w k (Block.branch r x y) s (1 + n + 1) t
  | stop {r : ℕ} {x : Block} {s : State w} (test : (s.mem r).msb = false) :
      SExec w k (Block.loop r x) s 2 s
  | more {r : ℕ} {x : Block} {s u t : State w} {m n : ℕ} (test : (s.mem r).msb = true)
      (body : SExec w k x s m u) (rest : SExec w k (Block.loop r x) u n t) :
      SExec w k (Block.loop r x) s (1 + m + 1 + n) t

/-! ## Soundness: a safe derivation is realised by the machine -/

theorem sexec_run {k : ℕ} {b : Block} {s : State w} {n : ℕ} {t : State w}
    (h : SExec w k b s n t) :
    ∀ (P : Program) (ω : ℕ → BitVec w) (c : Config w) (pc : ℕ),
      DynApproxIdx.Main.RangeTree.RAM.At P pc (b.code pc) → c.pc = pc → view c = s →
      (run P ω c n).pc = pc + b.size ∧ view (run P ω c n) = t ∧
      (run P ω c n).coinPos = c.coinPos ∧
      ∀ j ≤ n, NativeDyadicScheduler.Frame k c (run P ω c j) ∧
        (j < n → ∀ i, P[(run P ω c j).pc]? ≠ some (Instr.read i)) := by
  induction h with
  | skip s =>
    intro P ω c pc hAt hpc hv
    refine ⟨by simpa [run, Block.size] using hpc, by simpa [run] using hv, rfl, ?_⟩
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    exact ⟨frame_refl k c, fun h => absurd h (by omega)⟩
  | @prim op s t hsafe hok =>
    intro P ω c pc hAt hpc hv
    subst hv
    have hcode : (Block.prim op).code pc = [op.instr] := rfl
    rw [hcode] at hAt
    have hget : P[c.pc]? = some op.instr := by rw [hpc]; exact rat_head hAt
    have hstr : PrimStr op := primStr_of_safe k op _ hsafe
    have hst : IsStraight op.instr := isStraight_instr op hstr
    have ht : t = ⟨memStep op.instr c.mem, c.input, c.output⟩ := by
      rw [eval_eq op hstr] at hok
      exact (Option.some.inj hok).symm
    obtain ⟨hp, hm⟩ := step_straight P ω c op.instr hget hst
    obtain ⟨e1, e2, e3⟩ := step_straight_io P ω c op.instr hget hst
    have hr : run P ω c 1 = step P ω c := rfl
    have hnr : ∀ i, P[c.pc]? ≠ some (Instr.read i) := by
      intro i hi
      rw [hget] at hi
      have hh := Option.some.inj hi
      rw [hh] at hst
      exact hst
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hr, hp, hpc]; rfl
    · rw [hr, ht]
      show (⟨(step P ω c).mem, (step P ω c).input, (step P ω c).output⟩ : State w) = _
      rw [hm, e1, e2]
    · rw [hr]; exact e3
    · intro j hj
      rcases Nat.lt_or_ge j 1 with hj0 | hj1
      · have : j = 0 := by omega
        subst this
        exact ⟨frame_refl k c, fun _ => hnr⟩
      · have : j = 1 := by omega
        subst this
        refine ⟨⟨e1, e2, e3, ?_⟩, fun h => absurd h (by omega)⟩
        intro a ha hs
        rw [hr, hm]
        exact safeStep_of_primSafe k op _ hsafe a ha hs
  | @seq x y s u t m n left right ihl ihr =>
    intro P ω c pc hAt hpc hv
    have hcode : (Block.seq x y).code pc = x.code pc ++ y.code (pc + x.size) := rfl
    rw [hcode] at hAt
    have hAtx : DynApproxIdx.Main.RangeTree.RAM.At P pc (x.code pc) := rat_left hAt
    have hAty : DynApproxIdx.Main.RangeTree.RAM.At P (pc + x.size) (y.code (pc + x.size)) := by
      have := rat_right hAt
      rwa [code_length] at this
    obtain ⟨p1, v1, c1, f1⟩ := ihl P ω c pc hAtx hpc hv
    obtain ⟨p2, v2, c2, f2⟩ := ihr P ω (run P ω c m) (pc + x.size) hAty p1 v1
    rw [run_add' P ω c m n]
    refine ⟨?_, v2, by rw [c2, c1], ?_⟩
    · rw [p2]; simp only [Block.size]; omega
    · intro j hj
      by_cases hjm : j < m
      · obtain ⟨hf, hnr⟩ := f1 j hjm.le
        exact ⟨hf, fun _ => hnr hjm⟩
      · obtain ⟨j', rfl⟩ : ∃ j', j = m + j' := ⟨j - m, by omega⟩
        obtain ⟨hf2, hnr2⟩ := f2 j' (by omega)
        rw [run_add' P ω c m j']
        exact ⟨frame_trans (f1 m le_rfl).1 hf2, fun hlt => hnr2 (by omega)⟩
  | @yes r x y s t n test next ih =>
    intro P ω c pc hAt hpc hv
    subst hv
    have hcode : (Block.branch r x y).code pc =
        [Instr.bltz r (pc+2+y.size)] ++ (y.code (pc+1) ++
          ([Instr.jmp (pc+(2+x.size+y.size))] ++ x.code (pc+2+y.size))) := by simp only [Block.code,List.append_assoc]
    rw [hcode] at hAt
    have hAtc : DynApproxIdx.Main.RangeTree.RAM.At P pc (Instr.bltz r (pc+2+y.size) ::
        (y.code (pc+1) ++ ([Instr.jmp (pc+(2+x.size+y.size))] ++ x.code (pc+2+y.size)))) := hAt
    have hget : P[c.pc]? = some (Instr.bltz r (pc+2+y.size)) := by
      rw [hpc]; exact rat_head hAtc
    have h1 := rat_right hAt
    have h2 := rat_right h1
    have h3 := rat_right h2
    have hAtx : DynApproxIdx.Main.RangeTree.RAM.At P (pc+2+y.size) (x.code (pc+2+y.size)) := by
      have e : pc + [Instr.bltz r (pc+2+y.size)].length + (y.code (pc+1)).length +
          [Instr.jmp (pc+(2+x.size+y.size))].length = pc + 2 + y.size := by
        simp only [List.length_singleton, code_length]; omega
      rwa [e] at h3
    have hstep : step P ω c = { c with pc := pc+2+y.size } :=
      step_bltz_true P ω c hget test
    have hnr0 : ∀ i, P[c.pc]? ≠ some (Instr.read i) := by
      intro i hi; rw [hget] at hi; cases hi
    obtain ⟨p1, v1, c1, f1⟩ := ih P ω { c with pc := pc+2+y.size } (pc+2+y.size) hAtx rfl rfl
    rw [run_one_then, hstep]
    refine ⟨?_, v1, c1, ?_⟩
    · rw [p1]; simp only [Block.size]; omega
    · intro j hj
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · subst hj0
        exact ⟨frame_refl k c, fun _ => hnr0⟩
      · obtain ⟨j', rfl⟩ : ∃ j', j = 1 + j' := ⟨j - 1, by omega⟩
        obtain ⟨hf, hnr⟩ := f1 j' (by omega)
        rw [run_one_then, hstep]
        exact ⟨frame_trans (frame_pc c _) hf, fun hlt => hnr (by omega)⟩
  | @no r x y s t n test next ih =>
    intro P ω c pc hAt hpc hv
    subst hv
    have hcode : (Block.branch r x y).code pc =
        [Instr.bltz r (pc+2+y.size)] ++ (y.code (pc+1) ++
          ([Instr.jmp (pc+(2+x.size+y.size))] ++ x.code (pc+2+y.size))) := by simp only [Block.code,List.append_assoc]
    rw [hcode] at hAt
    have hAtc : DynApproxIdx.Main.RangeTree.RAM.At P pc (Instr.bltz r (pc+2+y.size) ::
        (y.code (pc+1) ++ ([Instr.jmp (pc+(2+x.size+y.size))] ++ x.code (pc+2+y.size)))) := hAt
    have hget : P[c.pc]? = some (Instr.bltz r (pc+2+y.size)) := by
      rw [hpc]; exact rat_head hAtc
    have h1 := rat_right hAt
    have hAty : DynApproxIdx.Main.RangeTree.RAM.At P (pc+1) (y.code (pc+1)) := by
      have := rat_left h1
      simpa using this
    have h2 := rat_right h1
    have hjmp : P[pc + 1 + y.size]? = some (Instr.jmp (pc+(2+x.size+y.size))) := by
      have := rat_head h2
      simpa [code_length] using this
    have hstep : step P ω c = { c with pc := c.pc + 1 } := step_bltz_false P ω c hget test
    have hnr0 : ∀ i, P[c.pc]? ≠ some (Instr.read i) := by
      intro i hi; rw [hget] at hi; cases hi
    obtain ⟨p1, v1, c1, f1⟩ := ih P ω { c with pc := c.pc + 1 } (pc+1) hAty
      (by show c.pc + 1 = pc + 1; rw [hpc]) rfl
    have hjpc : P[(run P ω { c with pc := c.pc + 1 } n).pc]? =
        some (Instr.jmp (pc+(2+x.size+y.size))) := by
      rw [p1]; exact hjmp
    have hjstep : step P ω (run P ω { c with pc := c.pc + 1 } n) =
        { run P ω { c with pc := c.pc + 1 } n with pc := pc+(2+x.size+y.size) } :=
      step_jmp P ω _ hjpc
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [run_succ_right, run_one_then, hstep, hjstep]; rfl
    · rw [run_succ_right, run_one_then, hstep, hjstep]; exact v1
    · rw [run_succ_right, run_one_then, hstep, hjstep]; exact c1
    · intro j hj
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · subst hj0
        exact ⟨frame_refl k c, fun _ => hnr0⟩
      · by_cases hjn : j ≤ 1 + n
        · obtain ⟨j', rfl⟩ : ∃ j', j = 1 + j' := ⟨j - 1, by omega⟩
          obtain ⟨hf, hnr⟩ := f1 j' (by omega)
          rw [run_one_then, hstep]
          refine ⟨frame_trans (frame_pc c _) hf, fun _ => ?_⟩
          by_cases hjj : j' < n
          · exact hnr hjj
          · have hjn' : j' = n := by omega
            rw [hjn']
            intro i hi
            rw [hjpc] at hi
            cases hi
        · have hj' : j = 1 + n + 1 := by omega
          subst hj'
          rw [run_succ_right, run_one_then, hstep, hjstep]
          exact ⟨frame_trans (frame_trans (frame_pc c _) (f1 n le_rfl).1) (frame_pc _ _),
            fun hlt => absurd hlt (by omega)⟩
  | @stop r x s test =>
    intro P ω c pc hAt hpc hv
    subst hv
    have hcode : (Block.loop r x).code pc =
        Instr.bltz r (pc+2) :: Instr.jmp (pc+(3+x.size)) ::
          (x.code (pc+2) ++ [Instr.jmp pc]) := rfl
    rw [hcode] at hAt
    have hget : P[c.pc]? = some (Instr.bltz r (pc+2)) := by
      rw [hpc]; exact rat_head hAt
    have hjmp : P[pc+1]? = some (Instr.jmp (pc+(3+x.size))) := by
      have := rat_head (rat_tail hAt)
      simpa using this
    have hstep : step P ω c = { c with pc := c.pc + 1 } := step_bltz_false P ω c hget test
    have hjpc : P[(step P ω c).pc]? = some (Instr.jmp (pc+(3+x.size))) := by
      rw [hstep]
      show P[c.pc + 1]? = _
      rw [hpc]; exact hjmp
    have hstep2 : step P ω (step P ω c) = { step P ω c with pc := pc+(3+x.size) } :=
      step_jmp P ω _ hjpc
    have hr : run P ω c 2 = step P ω (step P ω c) := rfl
    have hnr0 : ∀ i, P[c.pc]? ≠ some (Instr.read i) := by
      intro i hi; rw [hget] at hi; cases hi
    have hnr1 : ∀ i, P[(step P ω c).pc]? ≠ some (Instr.read i) := by
      intro i hi; rw [hjpc] at hi; cases hi
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hr, hstep2]; rfl
    · rw [hr, hstep2, hstep]; rfl
    · rw [hr, hstep2, hstep]
    · intro j hj
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      · exact ⟨frame_refl k c, fun _ => hnr0⟩
      · refine ⟨?_, fun _ => hnr1⟩
        show NativeDyadicScheduler.Frame k c (step P ω c)
        rw [hstep]; exact frame_pc c _
      · refine ⟨?_, fun h => absurd h (by omega)⟩
        rw [hr, hstep2, hstep]
        exact frame_trans (frame_pc c _) (frame_pc _ _)
  | @more r x s u t m n test body rest ihb ihr =>
    intro P ω c pc hAt0 hpc hv
    subst hv
    have hcode : (Block.loop r x).code pc =
        Instr.bltz r (pc+2) :: Instr.jmp (pc+(3+x.size)) ::
          (x.code (pc+2) ++ [Instr.jmp pc]) := rfl
    have hAt : DynApproxIdx.Main.RangeTree.RAM.At P pc (Instr.bltz r (pc+2) ::
        Instr.jmp (pc+(3+x.size)) :: (x.code (pc+2) ++ [Instr.jmp pc])) := by
      rw [← hcode]; exact hAt0
    have hget : P[c.pc]? = some (Instr.bltz r (pc+2)) := by
      rw [hpc]; exact rat_head hAt
    have h2 := rat_tail (rat_tail hAt)
    have e2 : pc + 1 + 1 = pc + 2 := by omega
    rw [e2] at h2
    have hAtx : DynApproxIdx.Main.RangeTree.RAM.At P (pc+2) (x.code (pc+2)) := rat_left h2
    have hback : P[pc + 2 + x.size]? = some (Instr.jmp pc) := by
      have := rat_head (rat_right h2)
      simpa [code_length] using this
    have hstep : step P ω c = { c with pc := pc + 2 } := step_bltz_true P ω c hget test
    have hnr0 : ∀ i, P[c.pc]? ≠ some (Instr.read i) := by
      intro i hi; rw [hget] at hi; cases hi
    obtain ⟨p1, v1, c1, f1⟩ := ihb P ω { c with pc := pc + 2 } (pc+2) hAtx rfl rfl
    have hjpc : P[(run P ω { c with pc := pc + 2 } m).pc]? = some (Instr.jmp pc) := by
      rw [p1]; exact hback
    have hjstep : step P ω (run P ω { c with pc := pc + 2 } m) =
        { run P ω { c with pc := pc + 2 } m with pc := pc } := step_jmp P ω _ hjpc
    obtain ⟨p2, v2, c2, f2⟩ := ihr P ω { run P ω { c with pc := pc + 2 } m with pc := pc } pc hAt0
      rfl (by show view (run P ω { c with pc := pc + 2 } m) = u; exact v1)
    have hfr : NativeDyadicScheduler.Frame k c
        { run P ω { c with pc := pc + 2 } m with pc := pc } :=
      frame_trans (frame_trans (frame_pc c _) (f1 m le_rfl).1) (frame_pc _ _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [run_add', run_succ_right, run_one_then, hstep, hjstep]; exact p2
    · rw [run_add', run_succ_right, run_one_then, hstep, hjstep]; exact v2
    · rw [run_add', run_succ_right, run_one_then, hstep, hjstep]; exact c2.trans c1
    · intro j hj
      rcases Nat.lt_or_ge j (1 + m + 1) with hjA | hjC
      · rcases Nat.eq_zero_or_pos j with hj0 | hjpos
        · subst hj0
          exact ⟨frame_refl k c, fun _ => hnr0⟩
        · obtain ⟨j', rfl⟩ : ∃ j', j = 1 + j' := ⟨j - 1, by omega⟩
          obtain ⟨hf, hnr⟩ := f1 j' (by omega)
          rw [run_one_then, hstep]
          refine ⟨frame_trans (frame_pc c _) hf, fun _ => ?_⟩
          by_cases hjj : j' < m
          · exact hnr hjj
          · have hjm : j' = m := by omega
            rw [hjm]
            intro i hi
            rw [hjpc] at hi
            cases hi
      · obtain ⟨j', rfl⟩ : ∃ j', j = (1 + m + 1) + j' := ⟨j - (1 + m + 1), by omega⟩
        obtain ⟨hf, hnr⟩ := f2 j' (by omega)
        rw [run_add', run_succ_right, run_one_then, hstep, hjstep]
        exact ⟨frame_trans hfr hf, fun hlt => hnr (by omega)⟩

/-! ## Space and fragments from a derivation -/

theorem step_mem_cases (P : Program) (ω : ℕ → BitVec w) (c : Config w)
    (hnr : ∀ i, P[c.pc]? ≠ some (Instr.read i)) :
    (step P ω c).mem = c.mem ∨ ∃ x v, (step P ω c).mem = Function.update c.mem x v := by
  unfold step
  cases hP : P[c.pc]? with
  | none => exact Or.inl rfl
  | some ins =>
    cases ins with
    | bltz i l => exact Or.inl (by cases he : (c.mem i).msb <;> simp [he])
    | jmp l => exact Or.inl rfl
    | halt => exact Or.inl rfl
    | write i => exact Or.inl rfl
    | read i => exact absurd hP (hnr i)
    | _ => exact Or.inr ⟨_, _, rfl⟩

theorem used_step (P : Program) (ω : ℕ → BitVec w) (c : Config w)
    (hnr : ∀ i, P[c.pc]? ≠ some (Instr.read i)) :
    usedCells (step P ω c) ≤ usedCells c + 1 := by
  show {a | (step P ω c).mem a ≠ 0}.encard ≤ {a | c.mem a ≠ 0}.encard + 1
  rcases step_mem_cases P ω c hnr with h | ⟨x, v, h⟩
  · rw [h]; exact le_self_add
  · rw [h]
    calc {a | Function.update c.mem x v a ≠ 0}.encard
        ≤ (insert x {a | c.mem a ≠ 0}).encard := Set.encard_le_encard (nz_update c.mem x v)
      _ ≤ {a | c.mem a ≠ 0}.encard + 1 := Set.encard_insert_le _ _

theorem used_run_of_nonread (P : Program) (ω : ℕ → BitVec w) (c : Config w) (n : ℕ)
    (hnr : ∀ j < n, ∀ i, P[(run P ω c j).pc]? ≠ some (Instr.read i)) :
    ∀ j ≤ n, usedCells (run P ω c j) ≤ usedCells c + (j : ℕ∞) := by
  intro j
  induction j with
  | zero => intro _; simp [run]
  | succ j ih =>
    intro hj
    rw [run_succ_right]
    have h1 := used_step P ω (run P ω c j) (hnr j (by omega))
    have h2 := ih (by omega)
    calc usedCells (step P ω (run P ω c j)) ≤ usedCells (run P ω c j) + 1 := h1
      _ ≤ (usedCells c + (j : ℕ∞)) + 1 := by gcongr
      _ = usedCells c + ((j + 1 : ℕ) : ℕ∞) := by push_cast; ring

/-- From a safe derivation, the machine realises a framed fragment run. -/
theorem sexec_fragment {k : ℕ} {b : Block} {s t : State w} {n : ℕ}
    (h : SExec w k b s n t) (P : Program) (ω : ℕ → BitVec w) (c : Config w) (pc : ℕ)
    (hAt : DynApproxIdx.Main.RangeTree.RAM.At P pc (b.code pc)) (hpc : c.pc = pc)
    (hv : view c = s) (exit budget : ℕ) (hexit : exit = pc + b.size) (hn : n ≤ budget)
    (post : Config w → Prop) (hpost : ∀ z : Config w, view z = t → post z) :
    NativeDyadicScheduler.FragmentRun P ω c exit k budget post := by
  obtain ⟨p, v, _, f⟩ := sexec_run h P ω c pc hAt hpc hv
  refine fragRun_intro P ω c exit k budget n post hn (by rw [p, hexit]) (hpost _ v) ?_ ?_
  · intro j hj hc
    obtain ⟨⟨i, hi⟩, _⟩ := hc
    exact ((f j hj.le).2 hj i) hi
  · intro j hj
    refine ⟨(f j hj).1, used_run_of_nonread P ω c n (fun j' hj' i => ((f j' hj'.le).2 hj') i) j hj⟩

end DynApproxIdx.Main.SchedLib

namespace DynApproxIdx.Main.SchedLib

open DynBrooks DynApproxIdx.Main.MachineLemmas
open DynApproxIdx.Main.RangeTree.RAM (Prim Block State Exec view put)

variable {w : ℕ}



/-- Loop rule: if `Inv j` decides the loop test (`msb` of `r` iff `j < stop`) and each body
iteration advances `Inv j → Inv (j+1)` within cost `B`, then the loop runs `stop - j`
iterations in at most `d*(B+2)+2` machine steps. -/
theorem sexec_loop {k r : ℕ} {body : Block} (Inv : ℕ → State w → Prop) (B stop : ℕ)
    (hmsb : ∀ j s, Inv j s → j ≤ stop → ((s.mem r).msb = true ↔ j < stop))
    (hbody : ∀ j s, Inv j s → j < stop →
      ∃ t m, SExec w k body s m t ∧ m ≤ B ∧ Inv (j+1) t) :
    ∀ (d j : ℕ) (s : State w), Inv j s → j + d = stop →
      ∃ t n, SExec w k (Block.loop r body) s n t ∧ n ≤ d * (B + 2) + 2 ∧ Inv stop t := by
  intro d
  induction d with
  | zero =>
    intro j s hI hj
    have hj' : j = stop := by omega
    subst hj'
    have hm : (s.mem r).msb = false := by
      have := hmsb j s hI le_rfl
      cases h : (s.mem r).msb
      · rfl
      · have := this.mp h; omega
    exact ⟨s, 2, SExec.stop hm, by omega, hI⟩
  | succ d ih =>
    intro j s hI hj
    have hlt : j < stop := by omega
    have hm : (s.mem r).msb = true := (hmsb j s hI (by omega)).mpr hlt
    obtain ⟨u, m, hb, hmB, hIu⟩ := hbody j s hI hlt
    obtain ⟨t, n, hr, hnB, hIt⟩ := ih (j+1) u hIu (by omega)
    refine ⟨t, 1 + m + 1 + n, SExec.more hm hb hr, ?_, hIt⟩
    have e : (d+1) * (B+2) = d * (B+2) + (B+2) := by ring
    omega

/-- A `State` viewed as a configuration (only `mem` matters for sweep predicates). -/
def cfgOf (s : State w) : Config w := ⟨0, s.mem, s.input, 0, s.output, ∅⟩

theorem cfgOf_mem (s : State w) : (cfgOf s).mem = s.mem := rfl

theorem mem_of_view {z : Config w} {t : State w} (h : view z = t) : z.mem = t.mem := by
  have := congrArg State.mem h
  simpa [view] using this

theorem sweepHeader_congr {z z' : Config w} (h : z.mem = z'.mem) (b : ℕ × ℕ) :
    NativeDyadicScheduler.sweepHeader z b ↔ NativeDyadicScheduler.sweepHeader z' b := by
  simp only [NativeDyadicScheduler.sweepHeader, h]

theorem free_congr {z z' : Config w} (h : z.mem = z'.mem) (b : ℕ × ℕ) :
    NativeDyadicScheduler.free z b ↔ NativeDyadicScheduler.free z' b := by
  simp only [NativeDyadicScheduler.free, h]

theorem sweepState_congr {z z' : Config w} (h : z.mem = z'.mem) (b : ℕ × ℕ) (d : ℕ)
    (L : List (ℕ × ℕ)) :
    NativeDyadicScheduler.sweepState z b d L ↔ NativeDyadicScheduler.sweepState z' b d L := by
  simp only [NativeDyadicScheduler.sweepState, NativeDyadicScheduler.owner,
    NativeDyadicScheduler.word, h]

/-- Halving: if `Nat.pair a b < 2^w` (w ≥ 2), both components are below `2^(w-1)`.
This justifies signed (`bltz`) comparisons of `a` and `b`. -/
theorem pair_half {a b : ℕ} (hw : 2 ≤ w) (h : Nat.pair a b < 2 ^ w) :
    a < 2 ^ (w - 1) ∧ b < 2 ^ (w - 1) := by
  have hp : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpos : 0 < 2 ^ (w - 1) := by positivity
  have sq : ∀ x : ℕ, x * x < 2 * 2 ^ (w - 1) → x < 2 ^ (w - 1) := by
    intro x hx
    by_contra hge
    push_neg at hge
    have : 2 ^ (w - 1) * 2 ^ (w - 1) ≤ x * x := Nat.mul_le_mul hge hge
    have h2 : 2 ≤ 2 ^ (w - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  unfold Nat.pair at h
  split_ifs at h with hab
  · have := sq b (by nlinarith); omega
  · have := sq a (by nlinarith); omega

end DynApproxIdx.Main.SchedLib

namespace DynApproxIdx.Main.SchedLib

open DynBrooks DynApproxIdx.Main.MachineLemmas
open DynApproxIdx.Main.RangeTree.RAM (Prim Block State Exec view put)

variable {w : ℕ}



def pb (ps : List Prim) : Block := primBlock ps

def constB (r n f : ℕ) : Block := pb (constF r f n)

/-- `out := Nat.pair a b` (registers `a b` are read, `t` is scratch, `out ∉ {a,b}`).
Signed test on `a - b` is exact because both are `< 2^(w-1)` (see `pair_half`). -/
def pairP (out a b t : ℕ) : Block :=
  Block.seq (pb [Prim.sub t a b])
    (Block.branch t (pb [Prim.mul out b b, Prim.add out out a])
      (pb [Prim.mul out a a, Prim.add out out a, Prim.add out out b]))

/-- `out := addr K f i = 128 + pair K (pair f i)` with `f` in register `fr`, `i` in `ir`. -/
def cellAddrB (out fr ir t1 t2 : ℕ) : Block :=
  Block.seq (pairP t1 fr ir t2) (Block.seq (pairP out 0 t1 t2) (pb [Prim.add out out 6]))

def seqs : List Block → Block
  | [] => Block.skip
  | b :: bs => Block.seq b (seqs bs)


/-! ### Straight-line prim lists as `SExec` -/

def stP (p : Prim) (s : State w) : State w := ⟨memStep p.instr s.mem, s.input, s.output⟩

def PRun : List Prim → State w → State w
  | [], s => s
  | p :: ps, s => PRun ps (stP p s)

def PSafe (k : ℕ) : List Prim → State w → Prop
  | [], _ => True
  | p :: ps, s => PrimSafe k p s ∧ PSafe k ps (stP p s)

theorem sexec_pb (k : ℕ) : ∀ (ps : List Prim) (s : State w), PSafe k ps s →
    SExec w k (pb ps) s ps.length (PRun ps s) := by
  intro ps
  induction ps with
  | nil => intro s _; exact SExec.skip s
  | cons p ps ih =>
    intro s h
    have e1 : SExec w k (Block.prim p) s 1 (stP p s) :=
      SExec.prim h.1 (eval_eq p (primStr_of_safe k p s h.1) s)
    have e2 := ih (stP p s) h.2
    have := SExec.seq e1 e2
    rw [List.length_cons, Nat.add_comm]
    exact this

theorem primSafe_of_reg (k : ℕ) (p : Prim) (h : PrimReg p) (s : State w) : PrimSafe k p s := by
  cases p <;> first | exact h | exact h.elim

theorem psafe_reg (k : ℕ) : ∀ (ps : List Prim), (∀ p ∈ ps, PrimReg p) → ∀ s : State w, PSafe k ps s := by
  intro ps
  induction ps with
  | nil => intro _ s; trivial
  | cons p ps ih =>
    intro h s
    exact ⟨primSafe_of_reg k p (h p (by simp)) s, ih (fun q hq => h q (by simp [hq])) _⟩

theorem PRun_io : ∀ (ps : List Prim) (s : State w),
    (PRun ps s).input = s.input ∧ (PRun ps s).output = s.output := by
  intro ps
  induction ps with
  | nil => intro s; exact ⟨rfl, rfl⟩
  | cons p ps ih => intro s; exact ih (stP p s)

/-! ### Signed comparison and `Nat.pair` -/

theorem msb_sub_lt (hw : 1 ≤ w) (x y : BitVec w) (hx : x.toNat < 2 ^ (w - 1))
    (hy : y.toNat < 2 ^ (w - 1)) : (x - y).msb = decide (x.toNat < y.toNat) := by
  have hp : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
  have hx' := x.isLt
  have hy' := y.isLt
  rw [BitVec.msb_eq_decide, BitVec.toNat_sub]
  apply decide_eq_decide.mpr
  by_cases h : x.toNat < y.toNat
  · rw [Nat.mod_eq_of_lt (by omega)]
    constructor <;> intro _ <;> omega
  · have e : 2 ^ w - y.toNat + x.toNat = (x.toNat - y.toNat) + 2 ^ w := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    constructor <;> intro _ <;> omega

theorem pairP_sexec {k out a b t : ℕ} (hout : out < 128) (ht : t < 128)
    (hoa : out ≠ a) (hob : out ≠ b) (hta : t ≠ a) (htb : t ≠ b) (hw : 2 ≤ w)
    (s : State w) {x y : ℕ} (ha : (s.mem a).toNat = x) (hb : (s.mem b).toNat = y)
    (hp : Nat.pair x y < 2 ^ w) :
    ∃ (s' : State w) (n : ℕ), SExec w k (pairP out a b t) s n s' ∧ n ≤ 6 ∧
      (s'.mem out).toNat = Nat.pair x y ∧
      (∀ c, c ≠ out → c ≠ t → s'.mem c = s.mem c) ∧ s'.input = s.input ∧ s'.output = s.output := by
  obtain ⟨hxh, hyh⟩ := pair_half hw hp
  have hx : (s.mem a).toNat < 2 ^ (w - 1) := by rw [ha]; exact hxh
  have hy : (s.mem b).toNat < 2 ^ (w - 1) := by rw [hb]; exact hyh
  have e1 : SExec w k (pb [Prim.sub t a b]) s 1 (PRun [Prim.sub t a b] s) :=
    sexec_pb k _ s (psafe_reg k _ (by intro p hp; simp at hp; subst hp; exact ht) s)
  set s1 := PRun [Prim.sub t a b] s with hs1def
  have hs1 : s1.mem = Function.update s.mem t (s.mem a - s.mem b) := rfl
  have hs1io : s1.input = s.input ∧ s1.output = s.output := ⟨rfl, rfl⟩
  have hmsb : (s1.mem t).msb = decide (x < y) := by
    rw [hs1, val_update_self, msb_sub_lt (by omega) _ _ hx hy, ha, hb]
  have s1a : s1.mem a = s.mem a := by rw [hs1]; exact val_update_ne _ _ (Ne.symm hta)
  have s1b : s1.mem b = s.mem b := by rw [hs1]; exact val_update_ne _ _ (Ne.symm htb)
  by_cases hxy : x < y
  · have hpair : Nat.pair x y = y * y + x := pair_k_lt x y hxy
    have e2 : SExec w k (pb [Prim.mul out b b, Prim.add out out a]) s1 2
        (PRun [Prim.mul out b b, Prim.add out out a] s1) :=
      sexec_pb k _ s1 (psafe_reg k _ (by
        intro p hp; simp at hp; rcases hp with rfl | rfl <;> exact hout) s1)
    have hm : (PRun [Prim.mul out b b, Prim.add out out a] s1).mem =
        Function.update (Function.update s1.mem out (s1.mem b * s1.mem b)) out
          (s1.mem b * s1.mem b + s1.mem a) := by
      funext c
      simp [PRun, stP, Prim.instr, memStep, Function.update_apply, Ne.symm hoa, Ne.symm hob]; split_ifs <;> rfl
    have hmm : (s1.mem b * s1.mem b).toNat = y * y := by
      rw [toNat_mul_of_lt _ _ (by rw [s1b, hb]; rw [hpair] at hp; nlinarith), s1b, hb]
    have hsum : (s1.mem b * s1.mem b + s1.mem a).toNat = y * y + x := by
      rw [toNat_add_of_lt _ _ (by rw [hmm, s1a, ha]; rw [hpair] at hp; omega), hmm, s1a, ha]
    refine ⟨_, 1 + (1 + 2), SExec.seq e1 (SExec.yes (by rw [hmsb]; simpa using hxy) e2),
      by omega, ?_, ?_, ?_, ?_⟩
    · rw [hm, val_update_self, hsum, hpair]
    · intro c hc1 hc2
      rw [hm, val_update_ne _ _ hc1, val_update_ne _ _ hc1, hs1]
      exact val_update_ne _ _ hc2
    · exact (PRun_io _ s1).1
    · exact (PRun_io _ s1).2
  · have hyx : y ≤ x := by omega
    have hpair : Nat.pair x y = x * x + x + y := by unfold Nat.pair; rw [if_neg hxy]
    have e2 : SExec w k (pb [Prim.mul out a a, Prim.add out out a, Prim.add out out b]) s1 3
        (PRun [Prim.mul out a a, Prim.add out out a, Prim.add out out b] s1) :=
      sexec_pb k _ s1 (psafe_reg k _ (by
        intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> exact hout) s1)
    have hm : (PRun [Prim.mul out a a, Prim.add out out a, Prim.add out out b] s1).mem =
        Function.update (Function.update (Function.update s1.mem out (s1.mem a * s1.mem a)) out
          (s1.mem a * s1.mem a + s1.mem a)) out
          (s1.mem a * s1.mem a + s1.mem a + s1.mem b) := by
      funext c
      simp [PRun, stP, Prim.instr, memStep, Function.update_apply, Ne.symm hoa, Ne.symm hob]; split_ifs <;> rfl
    have hmm : (s1.mem a * s1.mem a).toNat = x * x := by
      rw [toNat_mul_of_lt _ _ (by rw [s1a, ha]; rw [hpair] at hp; nlinarith), s1a, ha]
    have hma : (s1.mem a * s1.mem a + s1.mem a).toNat = x * x + x := by
      rw [toNat_add_of_lt _ _ (by rw [hmm, s1a, ha]; rw [hpair] at hp; omega), hmm, s1a, ha]
    refine ⟨_, 1 + (1 + 3 + 1), SExec.seq e1 (SExec.no (by rw [hmsb]; simpa using hxy) e2),
      by omega, ?_, ?_, ?_, ?_⟩
    · have hfin : (s1.mem a * s1.mem a + s1.mem a + s1.mem b).toNat = x * x + x + y := by
        rw [toNat_add_of_lt _ _ (by rw [hma, s1b, hb]; rw [hpair] at hp; omega), hma, s1b, hb]
      rw [hm, val_update_self, hfin, hpair]
    · intro c hc1 hc2
      rw [hm, val_update_ne _ _ hc1, val_update_ne _ _ hc1, val_update_ne _ _ hc1, hs1]
      exact val_update_ne _ _ hc2
    · exact (PRun_io _ s1).1
    · exact (PRun_io _ s1).2

end DynApproxIdx.Main.SchedLib

namespace DynApproxIdx.Main.SchedLib

open DynBrooks DynApproxIdx.Main.MachineLemmas
open DynApproxIdx.Main.RangeTree.RAM (Prim Block State Exec view put)

variable {w : ℕ}

theorem pRun_mem (ps : List Prim) (s : State w) :
    (PRun ps s).mem = memRun (ps.map Prim.instr) s.mem := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih => exact ih (stP p s)

theorem constB_spec {k r n f : ℕ} (hr : r + 1 < 128) (hw : 1 < 2 ^ w)
    (hf : n < 2 ^ f) (hn : n < 2 ^ w) (s : State w) :
    ∃ t : State w, SExec w k (constB r n f) s (constF r f n).length t ∧
      (t.mem r).toNat = n ∧ (∀ a, a ≠ r → a ≠ r + 1 → t.mem a = s.mem a) ∧
      t.input = s.input ∧ t.output = s.output := by
  refine ⟨_, sexec_pb k _ s (psafe_reg k _ (constF_reg r hr f n) s),?_,?_,PRun_io _ s⟩
  · rw [pRun_mem]; exact (constF_spec r hw f n s.mem hf hn).1
  · rw [pRun_mem]; exact (constF_spec r hw f n s.mem hf hn).2

end DynApproxIdx.Main.SchedLib


namespace DynApproxIdx.Main.SchedT34
open DynBrooks DynApproxIdx.Main.NativeDyadicScheduler
open DynApproxIdx.Main.DelayedDyadicCover (Block)

/-! ### I2: addresses -/

theorem addr_eq_iff {k f i k' f' i' : ℕ} :
    addr k f i = addr k' f' i' ↔ k = k' ∧ f = f' ∧ i = i' := by
  simp [addr, Nat.pair_eq_pair]

theorem addr_ge (k f i : ℕ) : 128 ≤ addr k f i := Nat.le_add_right _ _

theorem inSlot_addr {k f i : ℕ} (h : f ≤ 7) : inSlot k (addr k f i) := ⟨f, h, i, rfl⟩

/-- Physical address separation between the virtual-memory field and the bookkeeping fields. -/
theorem addr_ne_of_field {k f i f' i' : ℕ} (h : f ≠ f') : addr k f i ≠ addr k f' i' :=
  fun e => h (addr_eq_iff.mp e).2.1

theorem addr_ne_of_slot {k k' f i f' i' : ℕ} (h : k ≠ k') : addr k f i ≠ addr k' f' i' :=
  fun e => h (addr_eq_iff.mp e).1

/-- Virtual cell `j` of slot `k` lives at host address `vcell k j`. -/
def vcell (k j : ℕ) : ℕ := addr k 1 j

theorem vcell_inj {k j j' : ℕ} (h : vcell k j = vcell k j') : j = j' :=
  (addr_eq_iff.mp h).2.2

theorem data_eq_mem {w : ℕ} (s : Config w) (k j : ℕ) : data s k j = s.mem (vcell k j) := rfl

/-! ### I4: overflow -/

theorem sq_le_pair (x y : ℕ) : x * x ≤ Nat.pair x y ∧ y * y ≤ Nat.pair x y := by
  unfold Nat.pair
  split_ifs with h
  · constructor <;> nlinarith
  · constructor <;> nlinarith [Nat.not_lt.mp h]

/-- Any index below the address bound is below `2^(w-1)`, so a signed test `bltz` on
differences/counters of such indices is sound. -/
theorem index_lt_half {w k bound i : ℕ} (hw : 2 ≤ w) (hfit : addressFits w k bound)
    (hi : i < bound) : i < 2 ^ (w - 1) := by
  by_contra h
  push_neg at h
  have h1 := Nat.mul_le_mul h h
  have h2 : 2 ^ (w - 1) * 2 ^ (w - 1) = 2 ^ ((w - 1) + (w - 1)) := (pow_add 2 (w - 1) (w - 1)).symm
  have h3 : 2 ^ w ≤ 2 ^ ((w - 1) + (w - 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 := hfit 0 (by norm_num) i hi
  have h5 := (sq_le_pair 0 i).2
  have h6 := Nat.right_le_pair k (Nat.pair 0 i)
  unfold addr at h4
  linarith

/-! ### I3: extending the first-touch log by one location -/

theorem payloadLog_append {w : ℕ} {s s' : Config w} {b : Block} {L : List (ℕ × ℕ)} {f i : ℕ}
    (hL : payloadLog s b L) (hnew : (f, i) ∉ L) (hf1 : 1 ≤ f) (hf5 : f ≤ 5)
    (h60 : word s' (slot b) 6 (2 * L.length) = f)
    (h61 : word s' (slot b) 6 (2 * L.length + 1) = i)
    (h7 : word s' (slot b) 7 (Nat.pair f i) = L.length + 1)
    (h07 : word s' (slot b) 0 7 = L.length + 1)
    (hframe : ∀ a, (∃ d j, 1 ≤ d ∧ a = addr (slot b) d j) → a ≠ addr (slot b) 6 (2 * L.length) → a ≠ addr (slot b) 6 (2 * L.length + 1) →
        a ≠ addr (slot b) 7 (Nat.pair f i) → a ≠ addr (slot b) 0 7 → a ≠ addr (slot b) f i →
        s'.mem a = s.mem a) :
    payloadLog s' b (L ++ [(f, i)]) := by
  obtain ⟨hlen, hnd, hent, hcov, hzero, hback⟩ := hL
  set k := slot b with hk
  have fr6 : ∀ I, I ≠ 2 * L.length → I ≠ 2 * L.length + 1 →
      s'.mem (addr k 6 I) = s.mem (addr k 6 I) := by
    intro I h1 h2
    apply hframe _ ⟨6,I,by decide,rfl⟩
    · intro e; exact h1 (addr_eq_iff.mp e).2.2
    · intro e; exact h2 (addr_eq_iff.mp e).2.2
    · intro e; have := (addr_eq_iff.mp e).2.1; omega
    · intro e; have := (addr_eq_iff.mp e).2.1; omega
    · intro e; have := (addr_eq_iff.mp e).2.1; omega
  have fr7 : ∀ m, m ≠ Nat.pair f i → s'.mem (addr k 7 m) = s.mem (addr k 7 m) := by
    intro m h1
    apply hframe _ ⟨7,m,by decide,rfl⟩
    · intro e; have := (addr_eq_iff.mp e).2.1; omega
    · intro e; have := (addr_eq_iff.mp e).2.1; omega
    · intro e; exact h1 (addr_eq_iff.mp e).2.2
    · intro e; have := (addr_eq_iff.mp e).2.1; omega
    · intro e; have := (addr_eq_iff.mp e).2.1; omega
  have frF : ∀ F I, 1 ≤ F → F ≤ 5 → (F ≠ f ∨ I ≠ i) →
      s'.mem (addr k F I) = s.mem (addr k F I) := by
    intro F I hF1 hF5 h
    apply hframe _ ⟨F,I,hF1,rfl⟩
    · intro e; have := (addr_eq_iff.mp e).2.1; omega
    · intro e; have := (addr_eq_iff.mp e).2.1; omega
    · intro e; have := (addr_eq_iff.mp e).2.1; omega
    · intro e; have := (addr_eq_iff.mp e).2.1; omega
    · intro e
      obtain ⟨_, e1, e2⟩ := addr_eq_iff.mp e
      rcases h with h | h
      · exact h e1
      · exact h e2
  have wfr6 : ∀ I, I ≠ 2 * L.length → I ≠ 2 * L.length + 1 →
      word s' k 6 I = word s k 6 I := fun I a b' => by unfold word; rw [fr6 I a b']
  have wfr7 : ∀ m, m ≠ Nat.pair f i → word s' k 7 m = word s k 7 m :=
    fun m a => by unfold word; rw [fr7 m a]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, List.length_singleton]; exact h07
  · have := List.Nodup.concat hnew hnd
    simpa using this
  · intro j f' i' hj
    by_cases hjn : j < L.length
    · rw [List.getElem?_append_left hjn] at hj
      obtain ⟨a1, a2, a3, a4, a5⟩ := hent j f' i' hj
      have hne : Nat.pair f' i' ≠ Nat.pair f i := by
        intro e
        rw [Nat.pair_eq_pair] at e
        apply hnew
        rw [← e.1, ← e.2]
        exact List.mem_of_getElem? hj
      refine ⟨a1, a2, ?_, ?_, ?_⟩
      · rw [wfr6 (2 * j) (by omega) (by omega)]; exact a3
      · rw [wfr6 (2 * j + 1) (by omega) (by omega)]; exact a4
      · rw [wfr7 _ hne]; exact a5
    · have hge : L.length ≤ j := by omega
      rw [List.getElem?_append_right hge] at hj
      have hj0 : j - L.length = 0 := by
        by_contra hne
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
        rw [hm] at hj
        simp at hj
      rw [hj0] at hj
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      have hjn' : j = L.length := by omega
      subst hjn'
      exact ⟨hf1, hf5, h60, h61, h7⟩
  · intro F I hF1 hF5 hne
    by_cases h : F = f ∧ I = i
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · have h' : F ≠ f ∨ I ≠ i := by
        by_contra hh
        push_neg at hh
        exact h hh
      rw [frF F I hF1 hF5 h'] at hne
      exact List.mem_append_left _ (hcov F I hF1 hF5 hne)
  · intro I hI
    rw [List.length_append, List.length_singleton] at hI
    rw [fr6 I (by omega) (by omega)]
    exact hzero I (by omega)
  · intro m hm
    by_cases h : m = Nat.pair f i
    · exact ⟨f, i, by simp, h.symm⟩
    · rw [fr7 m h] at hm
      obtain ⟨F, I, hFI, e⟩ := hback m hm
      exact ⟨F, I, List.mem_append_left _ hFI, e⟩

end DynApproxIdx.Main.SchedT34


namespace DynApproxIdx.Main.SchedT34
open DynBrooks DynApproxIdx.Main.NativeDyadicScheduler DynApproxIdx.Main.SchedLib
open DynApproxIdx.Main.DelayedDyadicCover (Block)

/-- Loop lifting at the safe big-step level: if the body maps `R j` to `R (j+1)` with cost
`≤ K` while the loop register is negative, and the register is non-negative at `R n`,
then the loop runs `n` rounds at cost `≤ n*(K+2)+2`. -/
theorem sexec_loop_n {w k r : ℕ} {x : RangeTree.RAM.Block} (R : ℕ → RangeTree.RAM.State w → Prop)
    (K n : ℕ)
    (hbody : ∀ j < n, ∀ s, R j s → (s.mem r).msb = true ∧
      ∃ m ≤ K, ∃ t, SExec w k x s m t ∧ R (j + 1) t)
    (hend : ∀ s, R n s → (s.mem r).msb = false) :
    ∀ m j, j + m = n → ∀ s, R j s →
      ∃ c ≤ m * (K + 2) + 2, ∃ t, SExec w k (RangeTree.RAM.Block.loop r x) s c t ∧ R n t := by
  intro m
  induction m with
  | zero =>
    intro j hj s hR
    have : j = n := by omega
    subst this
    exact ⟨2, by omega, s, SExec.stop (hend s hR), hR⟩
  | succ m ih =>
    intro j hj s hR
    obtain ⟨hmsb, m1, hm1, t1, hx, hR1⟩ := hbody j (by omega) s hR
    obtain ⟨c, hc, t2, hl, hR2⟩ := ih (j + 1) (by omega) t1 hR1
    refine ⟨1 + m1 + 1 + c, ?_, t2, SExec.more hmsb hx hl, hR2⟩
    have : (m + 1) * (K + 2) = m * (K + 2) + (K + 2) := by ring
    omega

/-- One-step specification: one virtual step of the fixed program `Pv` is realised by
a fixed host block with at most `K` host steps, as a safe big-step derivation, preserving the
checkpoint relation of the scheduler, extending the first-touch log by at most one location,
and touching only checkpoint PC/cursor, the virtual-memory field (1), the log (fields 6, 7 and word (0,7)) and
host scratch registers (< 128, covered by `Frame`). -/
def VStepBody (Pv : Program) (body : RangeTree.RAM.Block) (K : ℕ) : Prop :=
  ∀ {w : ℕ} (b : Block) (input : List ℕ) (locations : List (ℕ × ℕ)) (virtual : Config w)
    (s : RangeTree.RAM.State w) (virtualLimit addressBound : ℕ),
    8 ≤ w → addressFits w (slot b) addressBound → 8 < addressBound →
    (∀ j < virtualLimit, j < addressBound ∧ Nat.pair 1 j < addressBound) →
    2 * (locations.length + 1) + 1 < addressBound →
    checkpoint (⟨0, s.mem, [], 0, [], ∅⟩ : Config w) b input virtual →
    payloadLog (⟨0, s.mem, [], 0, [], ∅⟩ : Config w) b locations →
    (s.mem 0).toNat = slot b → inputFits w input → input.length < addressBound →
    Pv.length + 1 < 2^w →
    AccessFits Pv virtualLimit virtual → (∀ i ≥ virtualLimit, virtual.mem i = 0) →
    ∃ m ≤ K, ∃ t, SExec w (slot b) body s m t ∧
      checkpoint (⟨0, t.mem, [], 0, [], ∅⟩ : Config w) b input
        (DynBrooks.step Pv (fun _ => 0) virtual) ∧
      (∃ locations', payloadLog (⟨0, t.mem, [], 0, [], ∅⟩ : Config w) b locations' ∧
        locations'.take locations.length = locations ∧ locations'.length ≤ locations.length + 1) ∧
      t.input = s.input ∧ t.output = s.output ∧
      (∀ i, i < 4 ∨ 22 ≤ i ∧ i < 128 → t.mem i = s.mem i) ∧
      (∀ i ≥ 4, i ≠ 7 → t.mem (addr (slot b) 0 i) = s.mem (addr (slot b) 0 i)) ∧
      (∀ f i, f ≠ 1 → f ≠ 6 → f ≠ 7 → f ≠ 0 → t.mem (addr (slot b) f i) = s.mem (addr (slot b) f i))

end DynApproxIdx.Main.SchedT34

namespace DynApproxIdx.Main.SchedT34
open DynBrooks NativeDyadicScheduler SchedLib MachineLemmas
open RangeTree.RAM (Prim State Block)
variable {w : ℕ}

def quotaInit := pb [Prim.sub 2 1 1, Prim.one 3, Prim.sub 2 2 1]
def quotaDec := pb [Prim.sub 1 1 3, Prim.sub 2 1 1, Prim.sub 2 2 1]
def quotaFrag (body : Block) := Block.seq quotaInit (.loop 2 (.seq body quotaDec))

def CountAt (q : ℕ) (s : State w) : Prop :=
  (s.mem 1).toNat = q ∧ (s.mem 2).msb = decide (0 < q) ∧ (s.mem 3).toNat = 1

theorem neg_test (hw : 8 ≤ w) (x : BitVec w) (hx : x.toNat < 2^(w-1)) :
    (-x).msb = decide (0 < x.toNat) := by
  rw [← BitVec.zero_sub]
  rw [msb_sub_lt (by omega) _ _ (by simp) hx]; simp

theorem quota_init {q k : ℕ} (s : State w) (hw : 8 ≤ w) (hq : q < 2^(w-1))
    (arg : (s.mem 1).toNat = q) :
    ∃ u, SExec w k quotaInit s 3 u ∧ CountAt q u ∧
      ∀ i, i = 0 ∨ 128 ≤ i → u.mem i = s.mem i := by
  refine ⟨_,sexec_pb k [Prim.sub 2 1 1, Prim.one 3, Prim.sub 2 2 1] s
     ⟨by simp [PrimSafe],by simp [PrimSafe],by simp [PrimSafe],trivial⟩,?_,?_⟩
  · have h := neg_test hw (s.mem 1) (by omega)
    have h1 : (1 : BitVec w).toNat = 1 := by
      exact toNat_one (by have := Nat.pow_le_pow_right (show 2 > 0 by decide) hw; omega)
    simp [CountAt,PRun,stP,Prim.instr,memStep,Function.update_apply,h,arg,h1,show 0 < w by omega]
  · intro i hi
    simp [PRun,stP,Prim.instr,memStep,Function.update_apply,show i ≠ 2 by omega,show i ≠ 3 by omega]

theorem quota_dec {q k : ℕ} (s : State w) (hw : 8 ≤ w) (hq : q+1 < 2^(w-1))
    (arg : CountAt (q+1) s) :
    ∃ u, SExec w k quotaDec s 3 u ∧ CountAt q u ∧
      ∀ i, i = 0 ∨ 128 ≤ i → u.mem i = s.mem i := by
  refine ⟨_,sexec_pb k [Prim.sub 1 1 3, Prim.sub 2 1 1, Prim.sub 2 2 1] s
     ⟨by simp [PrimSafe],by simp [PrimSafe],by simp [PrimSafe],trivial⟩,?_,?_⟩
  · have a := arg.1
    have b := arg.2.2
    have hx : (s.mem 1 - s.mem 3).toNat = q := by rw [toNat_sub_of_le _ _ (by omega),a,b];omega
    have h := neg_test hw (s.mem 1 - s.mem 3) (by omega)
    simp [CountAt,PRun,stP,Prim.instr,memStep,Function.update_apply,h,hx,b] <;> simpa [hx] using h
  · intro i hi
    simp [PRun,stP,Prim.instr,memStep,Function.update_apply,show i ≠ 2 by omega,show i ≠ 1 by omega]

end DynApproxIdx.Main.SchedT34

namespace DynApproxIdx.Main.SchedT34
open DynBrooks NativeDyadicScheduler SchedLib MachineLemmas
open RangeTree.RAM (Prim State Block)
variable {w : ℕ}

theorem quota_lift {k K q : ℕ} {body : Block} (R : ℕ → State w → Prop)
    (hw : 8 ≤ w) (hq : q < 2^(w-1))
    (stable : ∀ j s t, R j s → (∀ i, i = 0 ∨ 128 ≤ i → t.mem i = s.mem i) → R j t)
    (step : ∀ j < q, ∀ s, R j s → ∃ m ≤ K, ∃ t, SExec w k body s m t ∧ R (j+1) t ∧
      ∀ i < 4, t.mem i = s.mem i)
    (s : State w) (start : R 0 s) (arg : (s.mem 1).toNat = q) :
    ∃ m ≤ (K + 5) * (q+1), ∃ t, SExec w k (quotaFrag body) s m t ∧ R q t := by
  let I := fun j t => R j t ∧ CountAt (q-j) t
  have tick (j : ℕ) (hj : j < q) (u : State w) (h : I j u) :
      (u.mem 2).msb = true ∧ ∃ m ≤ K+3, ∃ t, SExec w k (.seq body quotaDec) u m t ∧ I (j+1) t := by
    refine ⟨by rw [h.2.2.1]; simp [hj],?_⟩
    obtain ⟨m,hm,v,e,r,f⟩ := step j hj u h.1
    have cv : CountAt (q-(j+1)+1) v := by
      rw [show q-(j+1)+1 = q-j by omega]
      unfold CountAt
      rw [f 1 (by decide), f 2 (by decide), f 3 (by decide)]
      exact h.2
    obtain ⟨t,et,ct,ft⟩ := quota_dec (k := k) v hw (by omega) cv
    exact ⟨m+3,by omega,t,SExec.seq e et,stable _ _ _ r ft,ct⟩
  have last (u : State w) (h : I q u) : (u.mem 2).msb = false := by
    rw [h.2.2.1];simp
  obtain ⟨u,eu,cu,fu⟩ := quota_init (k := k) s hw hq arg
  obtain ⟨m,hm,t,et,rt,_⟩ := sexec_loop_n I (K+3) q tick last q 0 (by omega) u
    ⟨stable _ _ _ start fu,cu⟩
  refine ⟨3+m,?_,t,SExec.seq eu et,rt⟩
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (K+5) q]
  rw [show K+3+2 = K+5 by omega] at hm
  omega

end DynApproxIdx.Main.SchedT34

namespace DynApproxIdx.Main.SchedT34
open DynBrooks NativeDyadicScheduler SchedLib
open RangeTree.RAM (State view)
open DelayedDyadicCover (Block building phaseSlots phaseStart)
open PairedStaticRectangles (Point)
variable {w : ℕ}

theorem advance_phase {b : Block} {n : ℕ} (h : building b n) :
    phaseSlots (n+1) b 1 = phaseSlots n b 1 + 1 := by
  have eq : phaseStart b 2 = phaseStart b 1 + DelayedDyadicCover.size b.1 := by
    unfold phaseStart;ring
  unfold building at h
  unfold phaseSlots
  omega

def host (s : State w) : Config w := ⟨0,s.mem,[],0,[],∅⟩

theorem cp_change {u v virt : Config w} {b : Block} {input : List ℕ}
    (h : ∀ f i, v.mem (addr (slot b) f i) = u.mem (addr (slot b) f i))
    (cp : checkpoint u b input virt) : checkpoint v b input virt := by
  have d : data v (slot b) = data u (slot b) := funext (fun i => h 1 i)
  simp only [checkpoint,owner,wordsAt,snapshot,word,d,h] at *
  exact cp

theorem pl_change {u v : Config w} {b : Block} {L : List (ℕ × ℕ)}
    (h : ∀ f i, v.mem (addr (slot b) f i) = u.mem (addr (slot b) f i))
    (pl : payloadLog u b L) : payloadLog v b L := by
  simp only [payloadLog,word,h] at *
  exact pl

def BuildAt (s : Config w) (b : Block) (pts : List Point) (L : List (ℕ × ℕ)) (start j : ℕ) (t : State w) :=
  (t.mem 0).toNat = slot b ∧ checkpoint (host t) b (pointWords pts) (wholeBuild pts (start+j)) ∧
  (∃ M, payloadLog (host t) b M ∧ M.take L.length = L ∧ M.length ≤ L.length+j) ∧
  (∀ i ≥ 4, i ≠ 7 → t.mem (addr (slot b) 0 i) = s.mem (addr (slot b) 0 i)) ∧
  ∀ f i, 3 ≤ f → f ≤ 5 → t.mem (addr (slot b) f i) = s.mem (addr (slot b) f i)

theorem stable_build (s : Config w) (b : Block) (pts : List Point) (L : List (ℕ × ℕ))
    (start j : ℕ) (u v : State w) (h : BuildAt s b pts L start j u)
    (f : ∀ i, i = 0 ∨ 128 ≤ i → v.mem i = u.mem i) : BuildAt s b pts L start j v := by
  have same (a i : ℕ) : (host v).mem (addr (slot b) a i) = (host u).mem (addr (slot b) a i) :=
    f _ (.inr (SchedLib.addr_ge _ _ _))
  obtain ⟨key,cp,⟨M,log,pr,len⟩,head,other⟩ := h
  exact ⟨by rw [f 0 (.inl rfl),key],cp_change same cp,⟨M,pl_change same log,pr,len⟩,
    fun i hi ne => (same 0 i).trans (head i hi ne),
    fun a i ha hb => (same a i).trans (other a i ha hb)⟩

theorem log_trans {L M N : List (ℕ × ℕ)} (h : M.take L.length = L)
    (h' : N.take M.length = M) : N.take L.length = L := by
  have le : L.length ≤ M.length := by
    have e := congrArg List.length h
    rw [List.length_take] at e
    omega
  have eq := congrArg (List.take L.length) h'
  rw [List.take_take,min_eq_left le,h] at eq
  exact eq

theorem resume_of_step {body : RangeTree.RAM.Block} {K : ℕ}
    (tick : VStepBody RangeTree.RAM.buildProgram body K) :
    ∃ (frag : RangeTree.RAM.Block) (C : ℕ), 0 < C ∧
      ∀ {w pc n quota virtualLimit addressBound : ℕ}
        (b : Block) (pts : List Point) (locations : List (ℕ × ℕ))
        (P : Program) (ω : ℕ → BitVec w) (s : Config w),
      w ≥ 8 → b.1 ≠ 0 → building b n →
      RangeTree.RAM.buildProgram.length + 1 < 2^w →
      s.pc = pc → RangeTree.RAM.At P pc (frag.code pc) → args s [slot b, quota] →
      inputFits w (pointWords pts) →
      (pointWords pts).length < addressBound →
      addressFits w (slot b) addressBound →
      8 < addressBound →
      (∀ j < virtualLimit, j < addressBound ∧ Nat.pair 1 j < addressBound) →
      2 * (locations.length + quota) + 1 < addressBound →
      BuildFits (w := w) virtualLimit pts (quota * (phaseSlots n b 1 + 1)) →
      payloadLog s b locations →
      checkpoint s b (pointWords pts) (wholeBuild pts (quota * phaseSlots n b 1)) →
      FragmentRun P ω s (pc + frag.size) (slot b) (C * (quota + 1)) fun z =>
        checkpoint z b (pointWords pts) (wholeBuild pts (quota * phaseSlots (n+1) b 1)) ∧
        (∃ locations', payloadLog z b locations' ∧ locations'.take locations.length = locations ∧
          locations'.length ≤ locations.length + quota) ∧
        (∀ i ≥ 4, i ≠ 7 → z.mem (addr (slot b) 0 i) = s.mem (addr (slot b) 0 i)) ∧
        ∀ f i, 3 ≤ f → f ≤ 5 → z.mem (addr (slot b) f i) = s.mem (addr (slot b) f i) := by
  refine ⟨quotaFrag body,K+5,by omega,?_⟩
  intro w pc n q lim aB b pts L P ω s hw _ build code hpc hAt args inp ilen fit big vl space bf pl cp
  let start := q * phaseSlots n b 1
  have hq := index_lt_half (by omega : 2 ≤ w) fit (show q < aB by omega)
  have initial : BuildAt s b pts L start 0 (view s) := by
    have same (a i : ℕ) : (host (view s)).mem (addr (slot b) a i) = s.mem (addr (slot b) a i) := rfl
    exact ⟨args 0 _ rfl, cp_change same cp,⟨L,pl_change same pl,by simp,le_rfl⟩,
      fun _ _ _ => rfl,fun _ _ _ _ => rfl⟩
  have doStep (j : ℕ) (hj : j < q) (u : State w) (h : BuildAt s b pts L start j u) :
      ∃ m ≤ K, ∃ t, SExec w (slot b) body u m t ∧ BuildAt s b pts L start (j+1) t ∧
        ∀ i < 4, t.mem i = u.mem i := by
    obtain ⟨key,cp',⟨M,log,pr,len⟩,head,other⟩ := h
    have hbf := bf (start+j) (by rw [Nat.mul_add,Nat.mul_one]; unfold start;omega)
    obtain ⟨m,hm,v,exec,ncp,⟨N,nlog,npr,nlen⟩,_,_,regs,hdr,rest⟩ :=
      tick b (pointWords pts) M (wholeBuild pts (start+j)) u lim aB hw fit big vl (by omega)
        cp' log key inp ilen code hbf.1 hbf.2
    refine ⟨m,hm,v,exec,⟨by rw [regs 0 (by decide),key],?_,⟨N,nlog,log_trans pr npr,by omega⟩,
      fun i hi ne => (hdr i hi ne).trans (head i hi ne),
      fun f i lo high => (rest f i (by omega) (by omega) (by omega) (by omega)).trans (other f i lo high)⟩,fun i h => regs i (.inl h)⟩
    rw [← Nat.add_assoc,wholeBuild, DynBrooks.run,Function.iterate_succ_apply']
    exact ncp
  obtain ⟨m,hm,t,exec,_,last,⟨M,log,pr,len⟩,head,other⟩ :=
    quota_lift _ hw hq (stable_build s b pts L start) doStep (view s) initial (args 1 _ rfl)
  refine sexec_fragment exec P ω s pc hAt hpc rfl _ _ rfl hm _ ?_
  intro z hz
  have same (a i : ℕ) : z.mem (addr (slot b) a i) = (host t).mem (addr (slot b) a i) := by
    rw [mem_of_view hz];rfl
  rw [advance_phase build, Nat.mul_add, Nat.mul_one]
  exact ⟨cp_change same last, ⟨M,pl_change same log,pr,len⟩,
    fun i hi ne => (same 0 i).trans (head i hi ne),
    fun f i lo high => (same f i).trans (other f i lo high)⟩
end DynApproxIdx.Main.SchedT34

namespace DynApproxIdx.Main.SchedT34
open DynBrooks NativeDyadicScheduler SchedLib MachineLemmas
open RangeTree.RAM (Prim State Block)
variable {w k : ℕ}

/-- A fixed straight-line test. Register 4 is a residual program counter,
register 5 is one. Decrementing on a hit wraps, but the selected block
has no precondition on register 4. -/
def pcTest := pb [Prim.div 7 4 4,Prim.sub 7 7 5,Prim.sub 4 4 5]

def dispatch : List Block → Block
  | [] => .skip
  | x :: xs => .seq pcTest (.branch 7 x (dispatch xs))

def Unchanged (s t : State w) : Prop :=
  t.input = s.input ∧ t.output = s.output ∧ ∀ i, (i < 4 ∨ 22 ≤ i ∧ i < 128) ∨ 128 ≤ i → t.mem i = s.mem i

theorem Unchanged.trans {s u t : State w} (l : Unchanged s u) (r : Unchanged u t) :
    Unchanged s t :=
  ⟨r.1.trans l.1,r.2.1.trans l.2.1,fun i hi => (r.2.2 i hi).trans (l.2.2 i hi)⟩

theorem pc_test (hw : 8 ≤ w) (s : State w) (pc : ℕ) (h4 : (s.mem 4).toNat = pc)
    (h5 : (s.mem 5).toNat = 1) :
    ∃ u, SExec w k pcTest s 3 u ∧ Unchanged s u ∧ (u.mem 5).toNat = 1 ∧
      (u.mem 7).msb = decide (pc = 0) ∧ (0 < pc → (u.mem 4).toNat = pc-1) := by
  refine ⟨_,sexec_pb k [Prim.div 7 4 4,Prim.sub 7 7 5,Prim.sub 4 4 5] s
    ⟨by simp [PrimSafe],by simp [PrimSafe],by simp [PrimSafe],trivial⟩,⟨rfl,rfl,?_⟩,?_,?_,?_⟩
  · intro i hi
    simp [PRun,stP,Prim.instr,memStep,Function.update_apply,show i ≠ 4 by omega,show i ≠ 7 by omega]
  · simpa [PRun,stP,Prim.instr,memStep,Function.update_apply] using h5
  · have big : 128 ≤ 2^(w-1) := Nat.pow_le_pow_right (show 2 > 0 by decide) (show 7 ≤ w-1 by omega)
    have h : (BitVec.udiv (s.mem 4) (s.mem 4)).toNat = if pc = 0 then 0 else 1 := by
      rw [toNat_udiv,h4]
      split
      · rename_i eq; simp [eq]
      · exact Nat.div_self (by omega)
    simp only [PRun,stP,Prim.instr,memStep,Function.update_apply,if_true,
      if_neg (show (7 : ℕ) ≠ 4 by decide), if_neg (show (5 : ℕ) ≠ 7 by decide)]
    rw [msb_sub_lt (by omega) _ _ (by rw [h]; split <;> omega) (by omega),h,h5]
    split <;> simp_all
  · intro hp
    simp only [PRun,stP,Prim.instr,memStep,Function.update_apply,if_true,
      if_neg (show (4 : ℕ) ≠ 7 by decide), if_neg (show (5 : ℕ) ≠ 7 by decide)]
    rw [toNat_sub_of_le _ _ (by omega),h4,h5]

theorem dispatch_spec (hw : 8 ≤ w) (xs : List Block) (K pc : ℕ)
    (s : State w) (h4 : (s.mem 4).toNat = pc) (h5 : (s.mem 5).toNat = 1)
    (Q : State w → Prop)
    (run : ∀ x, xs[pc]? = some x → ∀ u, Unchanged s u →
      ∃ n ≤ K, ∃ t, SExec w k x u n t ∧ Q t)
    (miss : xs[pc]? = none → ∀ u, Unchanged s u → Q u) :
    ∃ n ≤ K + xs.length * 5, ∃ t, SExec w k (dispatch xs) s n t ∧ Q t := by
  induction xs generalizing pc s with
  | nil => exact ⟨0,by omega,s,SExec.skip s,miss (by simp) s ⟨rfl,rfl,fun _ _ => rfl⟩⟩
  | cons x xs ih =>
    obtain ⟨u,e,f,h5',test,dec⟩ := pc_test (k := k) hw s pc h4 h5
    rw [List.length_cons]
    cases pc with
    | zero =>
      obtain ⟨n,hn,t,ex,q⟩ := run x rfl u f
      exact ⟨3+(1+n),by omega,t,SExec.seq e (SExec.yes (by simpa using test) ex),q⟩
    | succ j =>
      obtain ⟨n,hn,t,ex,q⟩ := ih j u (dec (by omega)) h5'
        (fun y hy z g => run y hy z (f.trans g)) (fun hm z g => miss hm z (f.trans g))
      exact ⟨3+(1+n+1),by omega,t,SExec.seq e (SExec.no (by simpa using test) ex),q⟩
end DynApproxIdx.Main.SchedT34

namespace DynApproxIdx.Main.SchedT34
open DynBrooks NativeDyadicScheduler SchedLib MachineLemmas
open RangeTree.RAM (Prim State Block)
variable {w k : ℕ}

def readPC : Block := .seq (constB 6 128 8) (.seq (pb [Prim.one 5])
    (.seq (pairP 4 0 5 7) (pb [Prim.add 4 4 6,Prim.load 4 4])))

theorem readPC_spec (hw : 8 ≤ w) (s : State w) (key : (s.mem 0).toNat = k)
    (fit : addr k 0 1 < 2^w) :
    ∃ n ≤ 40, ∃ t, SExec w k readPC s n t ∧ Unchanged s t ∧
      (t.mem 4).toNat = (s.mem (addr k 0 1)).toNat ∧ (t.mem 5).toNat = 1 := by
  have hw' : 256 ≤ 2 ^ w := Nat.pow_le_pow_right (show 2 > 0 by decide) hw
  obtain ⟨u,eu,hu,fu,iu,ou⟩ := constB_spec (k := k) (r := 6) (n := 128) (f := 8)
    (by decide) (by omega) (by decide) (by omega) s
  have ev := sexec_pb k [Prim.one 5] u ⟨by simp [PrimSafe],trivial⟩
  let v := PRun [Prim.one 5] u
  have fv (i : ℕ) (hi : i ≠ 5) : v.mem i = u.mem i := val_update_ne _ 1 hi
  have v5 : (v.mem 5).toNat = 1 := by
    change ((Function.update u.mem 5 1) 5).toNat = _
    rw [val_update_self]; exact toNat_one (by omega)
  have v0 : (v.mem 0).toNat = k := by rw [fv 0 (by decide),fu 0 (by decide) (by decide),key]
  have af : addr k 0 1 = 128 + Nat.pair k 1 := rfl
  rw [af] at fit
  obtain ⟨z,n,ez,hn,hz,fz,iz,oz⟩ := pairP_sexec (k := k) (out := 4) (t := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) v v0 v5 (by omega)
  have keep (i : ℕ) (hi : (i < 4 ∨ 22 ≤ i ∧ i < 128) ∨ 128 ≤ i) : z.mem i = s.mem i := by
    rw [fz i (by omega) (by omega), fv i (by omega),fu i (by omega) (by omega)]
  have a : (z.mem 4 + z.mem 6).toNat = addr k 0 1 := by
    have h6 : (z.mem 6).toNat = 128 := by rw [fz 6 (by decide) (by decide),fv 6 (by decide),hu]
    rw [toNat_add_of_lt _ _ (by omega),hz,h6,af,Nat.add_comm]
  have e := sexec_pb k [Prim.add 4 4 6,Prim.load 4 4] z ⟨by simp [PrimSafe],by simp [PrimSafe],trivial⟩
  refine ⟨_,by have h : (constF 6 8 128).length ≤ 25 := (by decide); simp only [List.length_cons,List.length_nil]; omega,_,SExec.seq eu (SExec.seq ev (SExec.seq ez e)),⟨iz.trans iu,oz.trans ou,?_⟩,?_,?_⟩
  · intro i hi
    simp [PRun,stP,Prim.instr,memStep,Function.update_apply,show i ≠ 4 by omega,keep i hi]
  · have l := SchedLib.addr_ge k 0 1
    simp [PRun,stP,Prim.instr,memStep,Function.update_apply,a,show addr k 0 1 ≠ 4 by omega,keep _ (.inr l)]
  · simp [PRun,stP,Prim.instr,memStep,Function.update_apply,fz 5 (by decide) (by decide),v5]
end DynApproxIdx.Main.SchedT34

namespace DynApproxIdx.Main.SchedT34
open DynBrooks NativeDyadicScheduler SchedLib MachineLemmas
open RangeTree.RAM (Prim State Block)
variable {w k : ℕ}

theorem fetch_spec (hw : 8 ≤ w) (xs : List Block) (K pc : ℕ)
    (s : State w) (key : (s.mem 0).toNat = k) (fit : addr k 0 1 < 2^w)
    (hpc : (s.mem (addr k 0 1)).toNat = pc) (Q : State w → Prop)
    (run : ∀ x, xs[pc]? = some x → ∀ u, Unchanged s u →
      ∃ n ≤ K, ∃ t, SExec w k x u n t ∧ Q t)
    (miss : xs[pc]? = none → ∀ u, Unchanged s u → Q u) :
    ∃ n ≤ 40 + K + xs.length * 5, ∃ t, SExec w k (.seq readPC (dispatch xs)) s n t ∧ Q t := by
  obtain ⟨m,hm,u,eu,f,h4,h5⟩ := readPC_spec hw s key fit
  obtain ⟨n,hn,t,et,q⟩ := dispatch_spec (k := k) hw xs K pc u (h4.trans hpc) h5 Q
    (fun x hx z g => run x hx z (f.trans g)) (fun hm z g => miss hm z (f.trans g))
  exact ⟨m+n,by omega,t,SExec.seq eu et,q⟩
end DynApproxIdx.Main.SchedT34

namespace DynApproxIdx.Main.SchedT34
open DynBrooks NativeDyadicScheduler SchedLib
open DelayedDyadicCover (Block)

def InstrCases (Pv : Program) (emit : Instr → RangeTree.RAM.Block) (K : ℕ) : Prop :=
  ∀ {w : ℕ} (b : Block) (input : List ℕ) (locations : List (ℕ × ℕ)) (virtual : Config w)
    (s : RangeTree.RAM.State w) (virtualLimit addressBound : ℕ),
    8 ≤ w → addressFits w (slot b) addressBound → 8 < addressBound →
    (∀ j < virtualLimit, j < addressBound ∧ Nat.pair 1 j < addressBound) →
    2 * (locations.length + 1) + 1 < addressBound →
    checkpoint (⟨0, s.mem, [], 0, [], ∅⟩ : Config w) b input virtual →
    payloadLog (⟨0, s.mem, [], 0, [], ∅⟩ : Config w) b locations →
    (s.mem 0).toNat = slot b → inputFits w input → input.length < addressBound →
    Pv.length + 1 < 2^w →
    AccessFits Pv virtualLimit virtual → (∀ i ≥ virtualLimit, virtual.mem i = 0) →
    ∀ op, Pv[virtual.pc]? = some op → ∃ m ≤ K, ∃ t, SExec w (slot b) (emit op) s m t ∧
      checkpoint (⟨0, t.mem, [], 0, [], ∅⟩ : Config w) b input
        (DynBrooks.step Pv (fun _ => 0) virtual) ∧
      (∃ locations', payloadLog (⟨0, t.mem, [], 0, [], ∅⟩ : Config w) b locations' ∧
        locations'.take locations.length = locations ∧ locations'.length ≤ locations.length + 1) ∧
      t.input = s.input ∧ t.output = s.output ∧
      (∀ i, i < 4 ∨ 22 ≤ i ∧ i < 128 → t.mem i = s.mem i) ∧
      (∀ i ≥ 4, i ≠ 7 → t.mem (addr (slot b) 0 i) = s.mem (addr (slot b) 0 i)) ∧
      (∀ f i, f ≠ 1 → f ≠ 6 → f ≠ 7 → f ≠ 0 → t.mem (addr (slot b) f i) = s.mem (addr (slot b) f i))


theorem step_of_cases {P : Program} {emit : Instr → RangeTree.RAM.Block} {K : ℕ}
    (cases_ok : InstrCases P emit K) :
    VStepBody P (.seq readPC (dispatch (P.map emit))) (40 + K + (P.map emit).length * 5) := by
  intro w b input L v s lim aB hw fit big bounds space cp pl key inp ilen code acc zero
  have pc : (s.mem (addr (slot b) 0 1)).toNat = v.pc := cp.2.2.2.2.2.1
  refine fetch_spec hw _ K v.pc s key (fit 0 (by decide) 1 (by omega)) pc (fun t =>
    checkpoint (host t) b input (step P (fun _ => 0) v) ∧
    (∃ M, payloadLog (host t) b M ∧ M.take L.length = L ∧ M.length ≤ L.length + 1) ∧
    t.input = s.input ∧ t.output = s.output ∧ (∀ i, i < 4 ∨ 22 ≤ i ∧ i < 128 → t.mem i = s.mem i) ∧
    (∀ i ≥ 4, i ≠ 7 → t.mem (addr (slot b) 0 i) = s.mem (addr (slot b) 0 i)) ∧
    (∀ f i, f ≠ 1 → f ≠ 6 → f ≠ 7 → f ≠ 0 → t.mem (addr (slot b) f i) = s.mem (addr (slot b) f i))) ?_ ?_
  · intro x hx u keep
    rw [List.getElem?_map] at hx
    obtain ⟨op,hop,rfl⟩ := Option.map_eq_some_iff.mp hx
    have same (a i : ℕ) : (host u).mem (addr (slot b) a i) = (host s).mem (addr (slot b) a i) :=
      keep.2.2 _ (.inr (SchedLib.addr_ge _ _ _))
    obtain ⟨n,hn,t,e,ncp,npl,hi,ho,reg,hdr,fields⟩ :=
      cases_ok b input L v u lim aB hw fit big bounds space (cp_change same cp) (pl_change same pl)
        (by rw [keep.2.2 0 (.inl (by decide)),key]) inp ilen code acc zero op hop
    exact ⟨n,hn,t,e,ncp,npl,hi.trans keep.1,ho.trans keep.2.1,
      fun i h => (reg i h).trans (keep.2.2 _ (.inl h)),
      fun i h ne => (hdr i h ne).trans (same 0 i),
      fun a i a1 a6 a7 a0 => (fields a i a1 a6 a7 a0).trans (same a i)⟩
  · intro miss u keep
    have h : P[v.pc]? = none := by simpa using miss
    have same (a i : ℕ) : (host u).mem (addr (slot b) a i) = (host s).mem (addr (slot b) a i) :=
      keep.2.2 _ (.inr (SchedLib.addr_ge _ _ _))
    rw [show step P (fun _ => 0) v = v by simp [step,h]]
    exact ⟨cp_change same cp,⟨L,pl_change same pl,by simp,by omega⟩,keep.1,keep.2.1,
      fun i hi => keep.2.2 i (.inl hi),fun i _ _ => same 0 i,fun f i _ _ _ _ => same f i⟩
end DynApproxIdx.Main.SchedT34

namespace DynApproxIdx.Main.SchedT34
open DynBrooks NativeDyadicScheduler SchedLib
open DelayedDyadicCover (Block building phaseSlots phaseStart)
open PairedStaticRectangles (Point)

theorem resume_of_cases {emit : Instr → RangeTree.RAM.Block} {K : ℕ}
    (cases_ok : InstrCases RangeTree.RAM.buildProgram emit K) :
    ∃ (frag : RangeTree.RAM.Block) (C : ℕ), 0 < C ∧
      ∀ {w pc n quota virtualLimit addressBound : ℕ}
        (b : Block) (pts : List Point) (locations : List (ℕ × ℕ))
        (P : Program) (ω : ℕ → BitVec w) (s : Config w),
      w ≥ 8 → b.1 ≠ 0 → building b n →
      RangeTree.RAM.buildProgram.length + 1 < 2^w →
      s.pc = pc → RangeTree.RAM.At P pc (frag.code pc) → args s [slot b, quota] →
      inputFits w (pointWords pts) →
      (pointWords pts).length < addressBound →
      addressFits w (slot b) addressBound →
      8 < addressBound →
      (∀ j < virtualLimit, j < addressBound ∧ Nat.pair 1 j < addressBound) →
      2 * (locations.length + quota) + 1 < addressBound →
      BuildFits (w := w) virtualLimit pts (quota * (phaseSlots n b 1 + 1)) →
      payloadLog s b locations →
      checkpoint s b (pointWords pts) (wholeBuild pts (quota * phaseSlots n b 1)) →
      FragmentRun P ω s (pc + frag.size) (slot b) (C * (quota + 1)) fun z =>
        checkpoint z b (pointWords pts) (wholeBuild pts (quota * phaseSlots (n+1) b 1)) ∧
        (∃ locations', payloadLog z b locations' ∧ locations'.take locations.length = locations ∧
          locations'.length ≤ locations.length + quota) ∧
        (∀ i ≥ 4, i ≠ 7 → z.mem (addr (slot b) 0 i) = s.mem (addr (slot b) 0 i)) ∧
        ∀ f i, 3 ≤ f → f ≤ 5 → z.mem (addr (slot b) f i) = s.mem (addr (slot b) f i) :=
  resume_of_step (step_of_cases cases_ok)
end DynApproxIdx.Main.SchedT34

namespace DynApproxIdx.Main.SchedT34
open DynBrooks NativeDyadicScheduler
open DelayedDyadicCover (Block)
variable {w : ℕ} {b : Block} {L : List (ℕ × ℕ)} {s t : Config w}

theorem touched_iff (log : payloadLog s b L) (f i : ℕ) :
    s.mem (addr (slot b) 7 (Nat.pair f i)) ≠ 0 ↔ (f,i) ∈ L := by
  obtain ⟨_,_,entries,_,_,back⟩ := log
  constructor
  · intro ne
    obtain ⟨a,c,h,eq⟩ := back _ ne
    obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp eq
    exact h
  · intro h eq
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp h
    have p := (entries j f i hj).2.2.2.2
    simp [word,eq] at p

theorem touched_write (log : payloadLog s b L) (i : ℕ) (hi : (1,i) ∈ L)
    (len : word t (slot b) 0 7 = L.length)
    (frame : ∀ a j, 1 ≤ a → a ≠ 1 ∨ j ≠ i → t.mem (addr (slot b) a j) = s.mem (addr (slot b) a j)) :
    payloadLog t b L := by
  obtain ⟨_,nd,entries,cover,tailzero,back⟩ := log
  have f6 (j : ℕ) := frame 6 j (by decide) (.inl (by decide))
  have f7 (j : ℕ) := frame 7 j (by decide) (.inl (by decide))
  refine ⟨len,nd,?_,?_,?_,?_⟩
  · intro j a c h
    simp only [word,f6,f7]
    exact entries j a c h
  · intro a c lo high ne
    by_cases hit : a = 1 ∧ c = i
    · rw [hit.1,hit.2];exact hi
    rw [frame a c lo (by omega)] at ne
    exact cover a c lo high ne
  · intro j hj;rw [f6]; exact tailzero j hj
  · intro j hj;rw [f7] at hj; exact back j hj
end DynApproxIdx.Main.SchedT34


namespace DynApproxIdx.Main.SchedLib

open DynBrooks DynApproxIdx.Main.MachineLemmas
open DynApproxIdx.Main.RangeTree.RAM (Prim Block State Exec view put)
open DynApproxIdx.Main.NativeDyadicScheduler

variable {w : ℕ}

theorem cellAddrB_spec {K out fr ir f i : ℕ} (hout : out < 128)
    (ho0 : out ≠ 0) (ho6 : out ≠ 6) (ho16 : out ≠ 16)
    (hf : fr < 16) (hi : ir ≠ 16 ∧ ir ≠ 17) (hw : 2 ≤ w)
    (s : State w) (hK : (s.mem 0).toNat = K) (h6 : (s.mem 6).toNat = 128)
    (hfr : (s.mem fr).toNat = f) (hir : (s.mem ir).toNat = i)
    (hfit : addr K f i < 2^w) :
    ∃ t m, SExec w K (cellAddrB out fr ir 16 17) s m t ∧ m ≤ 13 ∧
      (t.mem out).toNat = addr K f i ∧
      (∀ a, a ≠ out → a ≠ 16 → a ≠ 17 → t.mem a = s.mem a) ∧
      t.input = s.input ∧ t.output = s.output := by
  change 128 + Nat.pair K (Nat.pair f i) < 2^w at hfit
  have hp : Nat.pair K (Nat.pair f i) < 2^w := by omega
  have hi' := (pair_half hw hp).2.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le w 1))
  obtain ⟨a,m,ea,ma,av,af,ai,ao⟩ := pairP_sexec (k:=K) (out:=16) (t:=17)
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) hw s hfr hir hi'
  have ak : (a.mem 0).toNat = K := by rw [af 0 (by decide) (by decide),hK]
  obtain ⟨b,n,eb,mb,bv,bf,bi,bo⟩ := pairP_sexec (k:=K) (t:=17)
    hout (by decide) ho0 ho16 (by decide) (by decide) hw a ak av hp
  have b6 : (b.mem 6).toNat = 128 := by
    rw [bf 6 ho6.symm (by decide),af 6 (by decide) (by decide),h6]
  have ec := sexec_pb K [Prim.add out out 6] b
    (psafe_reg K _ (by intro p h; simp at h; subst p; exact hout) b)
  refine ⟨_,_,SExec.seq ea (SExec.seq eb ec),by simp;omega,?_,?_,bi.trans ai,bo.trans ao⟩
  · change (Function.update b.mem out (b.mem out + b.mem 6) out).toNat = 128 + Nat.pair K (Nat.pair f i)
    rw [val_update_self,toNat_add_of_lt _ _ (by rw [bv,b6];omega),bv,b6,Nat.add_comm]
  · intro c co ct cu
    change Function.update b.mem out (b.mem out + b.mem 6) c = s.mem c
    rw [val_update_ne _ _ co,bf c co cu,af c ct cu]

end DynApproxIdx.Main.SchedLib
namespace DynApproxIdx.Main.SchedT34
open DynBrooks NativeDyadicScheduler SchedLib MachineLemmas
open RangeTree.RAM (State Prim Block put)
variable {w k f j : ℕ}
set_option maxHeartbeats 800000

def litB (r x : ℕ) := constB r x (x+1)
def litC (r x : ℕ) := (constF r (x+1) x).length

theorem lit_spec (s : State w) (hw : 8 ≤ w) (r x : ℕ)
    (hr : r + 1 < 128) (hx : x < 2^w) :
    ∃ t, SExec w k (litB r x) s (litC r x) t ∧ (t.mem r).toNat = x ∧
      (∀ a, a ≠ r → a ≠ r+1 → t.mem a = s.mem a) ∧ t.input = s.input ∧ t.output = s.output :=
  constB_spec hr (one_lt_pow_of_ge8 hw) (lt_trans (Nat.lt_succ_self x) (Nat.lt_two_pow_self)) hx s

def indexB (f : ℕ) := Block.seq (constB 6 128 8) (.seq (litB 8 f) (cellAddrB 12 8 10 16 17))
def indexC (f : ℕ) := (constF 6 8 128).length + (litC 8 f + 13)
def Guard (s t : State w) :=
  t.input = s.input ∧ t.output = s.output ∧ ∀ i, i < 4 ∨ 18 ≤ i → t.mem i = s.mem i
theorem Guard.trans {s t u : State w} (p : Guard s t) (q : Guard t u) : Guard s u :=
  ⟨q.1.trans p.1,q.2.1.trans p.2.1,fun i h => (q.2.2 i h).trans (p.2.2 i h)⟩

theorem index_spec (s : State w) (hw : 8 ≤ w) (key : (s.mem 0).toNat = k)
    (idx : (s.mem 10).toNat = j) (fit : addr k f j < 2^w) :
    ∃ n ≤ indexC f, ∃ t, SExec w k (indexB f) s n t ∧ Guard s t ∧ (t.mem 12).toNat = addr k f j := by
  have big : 256 ≤ 2^w := Nat.pow_le_pow_right (show 2 > 0 by decide) hw
  have hf : f < 2^w := by
    have := (Nat.left_le_pair f j).trans (Nat.right_le_pair k _)
    unfold addr at fit;omega
  obtain ⟨a,ea,ha,fa,ia,oa⟩ := constB_spec (k:=k) (r:=6) (n:=128) (f:=8)
    (by decide) (by omega) (by decide) (by omega) s
  obtain ⟨b,eb,hb,fb,ib,ob⟩ := lit_spec (k:=k) a hw 8 f (by decide) hf
  have bk : (b.mem 0).toNat = k := by rw [fb 0 (by decide) (by decide),fa 0 (by decide) (by decide),key]
  have bj : (b.mem 10).toNat = j := by rw [fb 10 (by decide) (by decide),fa 10 (by decide) (by decide),idx]
  have bs : (b.mem 6).toNat = 128 := by rw [fb 6 (by decide) (by decide),ha]
  obtain ⟨c,n,ec,cn,hc,fc,ic,oc⟩ := cellAddrB_spec (out:=12) (fr:=8) (ir:=10)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) b bk bs hb bj fit
  refine ⟨_,?_,c,.seq ea (.seq eb ec),⟨ic.trans (ib.trans ia),oc.trans (ob.trans oa),?_⟩,hc⟩
  · unfold indexC; omega
  · intro i hi; rw [fc i (by omega) (by omega) (by omega),fb i (by omega) (by omega),fa i (by omega) (by omega)]

def locB (f j : ℕ) := Block.seq (litB 10 j) (indexB f)
def locC (f j : ℕ) := litC 10 j + indexC f

theorem loc_spec (s : State w) (hw : 8 ≤ w) (key : (s.mem 0).toNat = k)
    (fit : addr k f j < 2^w) :
    ∃ n ≤ locC f j, ∃ t, SExec w k (locB f j) s n t ∧ Guard s t ∧ (t.mem 12).toNat = addr k f j := by
  have hj : j < 2^w := by
    have := (Nat.right_le_pair f j).trans (Nat.right_le_pair k _)
    unfold addr at fit;omega
  obtain ⟨u,eu,hu,fu,iu,ou⟩ := lit_spec (k:=k) s hw 10 j (by decide) hj
  have gu : Guard s u := ⟨iu,ou,fun i h => fu i (by omega) (by omega)⟩
  obtain ⟨n,hn,t,et,gt,ht⟩ := index_spec u hw (by rw [gu.2.2 0 (by decide),key]) hu fit
  exact ⟨_,Nat.add_le_add_left hn _,t,.seq eu et,gu.trans gt,ht⟩

def getB (f j r : ℕ) := Block.seq (locB f j) (.prim (.load r 12))
theorem get_spec (s : State w) (hw : 8 ≤ w) (key : (s.mem 0).toNat = k)
    (fit : addr k f j < 2^w) (r : ℕ) (hr : 18 ≤ r) (hr' : r < 128) :
    ∃ n ≤ locC f j+1, ∃ t, SExec w k (getB f j r) s n t ∧ t.input=s.input ∧ t.output=s.output ∧
      (∀ i, (i < 4 ∨ 18 ≤ i) → i ≠ r → t.mem i = s.mem i) ∧ t.mem r = s.mem (addr k f j) := by
  obtain ⟨n,hn,t,et,g,h⟩ := loc_spec s hw key fit
  refine ⟨n+1,by omega,_,.seq et (.prim hr' rfl),g.1,g.2.1,?_,?_⟩
  · intro i hi ne; simp [put,ne,g.2.2 i hi]
  · simp [put,h,g.2.2 _ (.inr (show 18 ≤ addr k f j by have := addr_ge k f j; omega))]

def putB (f j r : ℕ) := Block.seq (locB f j) (.prim (.store 12 r))
theorem store_spec (s : State w) (hw : 8 ≤ w) (key : (s.mem 0).toNat = k)
    (fit : addr k f j < 2^w) (hf : f ≤ 7) (r : ℕ) (hr : 18 ≤ r) :
    ∃ n ≤ locC f j+1, ∃ t, SExec w k (putB f j r) s n t ∧ t.input=s.input ∧ t.output=s.output ∧
      (∀ i, (i < 4 ∨ 18 ≤ i) → i ≠ addr k f j → t.mem i = s.mem i) ∧ t.mem (addr k f j) = s.mem r := by
  obtain ⟨n,hn,t,et,g,h⟩ := loc_spec s hw key fit
  have safe : PrimSafe k (.store 12 r) t := Or.inr (h.symm ▸ inSlot_addr hf)
  refine ⟨n+1,by omega,_,.seq et (.prim safe rfl),g.1,g.2.1,?_,?_⟩
  · intro i hi ne; simp [put,h,ne,g.2.2 i hi]
  · simp [put,h,g.2.2 r (.inr hr)]

abbrev Key := ℕ × ℕ
abbrev Locs := List Key
def Post (s t : State w) (b : Key) (xs : List ℕ) (L : Locs) (v : Config w) :=
  checkpoint (host t) b xs v ∧
  (∃ M, payloadLog (host t) b M ∧ M.take L.length = L ∧ M.length ≤ L.length+1) ∧
  t.input = s.input ∧ t.output = s.output ∧
  (∀ i, i < 4 ∨ 22 ≤ i ∧ i < 128 → t.mem i = s.mem i) ∧
  (∀ i ≥ 4, i ≠ 7 → t.mem (addr (slot b) 0 i) = s.mem (addr (slot b) 0 i)) ∧
  (∀ f i, f ≠ 1 → f ≠ 6 → f ≠ 7 → f ≠ 0 → t.mem (addr (slot b) f i) = s.mem (addr (slot b) f i))

variable {b : Key} {xs : List ℕ} {L : Locs} {s t u : State w} {v z : Config w}

def Clean (s t : State w) (b : Key) (xs : List ℕ) (L : Locs) (v : Config w) :=
  checkpoint (host t) b xs v ∧
  payloadLog (host t) b L ∧
  t.input = s.input ∧ t.output = s.output ∧
  (∀ i, i < 4 ∨ 22 ≤ i ∧ i < 128 → t.mem i = s.mem i) ∧
  (∀ i ≥ 4, i ≠ 7 → t.mem (addr (slot b) 0 i) = s.mem (addr (slot b) 0 i)) ∧
  (∀ f i, f ≠ 1 → f ≠ 6 → f ≠ 7 → f ≠ 0 → t.mem (addr (slot b) f i) = s.mem (addr (slot b) f i))

theorem Clean.post (p : Clean s t b xs L z) : Post s t b xs L z :=
  ⟨p.1,⟨L,p.2.1,by simp,by omega⟩,p.2.2⟩

theorem pc_post (cp : checkpoint (host s) b xs v) (log : payloadLog (host s) b L)
    (inp : z.input = v.input) (mem : z.mem = v.mem) (io : t.input=s.input) (oo : t.output=s.output)
    (fr : ∀ i, (i < 4 ∨ 22 ≤ i ∧ i < 128) ∨ 128 ≤ i → i ≠ addr (slot b) 0 1 → t.mem i = s.mem i)
    (pc : (t.mem (addr (slot b) 0 1)).toNat = z.pc) : Clean s t b xs L z := by
  have keep (a i : ℕ) (h : a ≠ 0 ∨ i ≠ 1) :
      t.mem (addr (slot b) a i) = s.mem (addr (slot b) a i) :=
    fr _ (.inr (addr_ge ..)) (by intro eq; rw [addr_eq_iff] at eq; omega)
  have kp (a i : ℕ) (h : a ≠ 0) : t.mem (addr (slot b) a i) = s.mem (addr (slot b) a i) :=
    keep a i (.inl h)
  have d : data (host t) (slot b) = data (host s) (slot b) := funext fun i => kp 1 i (by decide)
  have f0 := keep 0 0 (.inr (by decide))
  have f2 := keep 0 2 (.inr (by decide))
  have f3 := keep 0 3 (.inr (by decide))
  have f7 := keep 0 7 (.inr (by decide))
  refine ⟨?_,?_,io,oo,?_,fun i h _ => keep _ _ (.inr (by omega)),
    fun a i _ _ _ h => kp _ _ h⟩
  · simp only [checkpoint,owner,wordsAt,snapshot,word,d,host,f0,f2,f3,kp 2 _ (by decide),mem,inp] at cp ⊢
    exact ⟨cp.1,cp.2.1,cp.2.2.1,cp.2.2.2.1,cp.2.2.2.2.1,pc,d.trans cp.2.2.2.2.2.2⟩
  · obtain ⟨len,nd,entries,cover,tailzero,back⟩ := log
    refine ⟨?_,nd,?_,?_,?_,?_⟩
    · simpa only [word,host,f7] using len
    · intro i a c h
      simp only [word,host,kp 6 _ (by decide),kp 7 _ (by decide)]
      exact entries i a c h
    · intro a i lo hi ne
      apply cover a i lo hi
      exact fun eq => ne ((kp a i (by omega)).trans eq)
    · intro i hi;exact (kp 6 i (by decide)).trans (tailzero i hi)
    · intro i ne;exact back i (fun eq => ne ((kp 7 i (by decide)).trans eq))
  · intro i h; exact fr i (.inl h) (by have := addr_ge (slot b) 0 1; omega)

def pcCost := locC 0 1 + 1
def commitPC := putB 0 1 18

theorem commit_spec (hw : 8 ≤ w) (key : (s.mem 0).toNat = slot b)
    (fit : addr (slot b) 0 1 < 2^w) (cp : checkpoint (host s) b xs v)
    (log : payloadLog (host s) b L) (inp : z.input = v.input) (mem : z.mem = v.mem)
    (g : Unchanged s u) (pc : (u.mem 18).toNat = z.pc) :
    ∃ n ≤ pcCost, ∃ t, SExec w (slot b) commitPC u n t ∧ Clean s t b xs L z := by
  have ku : (u.mem 0).toNat = slot b := by rw [g.2.2 0 (by decide),key]
  obtain ⟨n,hn,t,et,it,ot,fr,hit⟩ := store_spec u hw ku fit (by decide) 18 le_rfl
  refine ⟨n,hn,t,et,pc_post cp log inp mem (it.trans g.1) (ot.trans g.2.1) ?_ (by rw [hit,pc])⟩
  intro i hi ne;exact (fr i (by omega) ne).trans (g.2.2 i hi)

def jumpB (l : ℕ) := Block.seq (litB 18 l) commitPC
def jumpC (l : ℕ) := litC 18 l + pcCost
theorem jump_spec (hw : 8 ≤ w) (key : (s.mem 0).toNat = slot b)
    (fit : addr (slot b) 0 1 < 2^w) (cp : checkpoint (host s) b xs v)
    (log : payloadLog (host s) b L) (inp : z.input = v.input) (mem : z.mem = v.mem)
    (g : Unchanged s u) (l : ℕ) (hl : l < 2^w) (pc : z.pc = l) :
    ∃ n ≤ jumpC l, ∃ t, SExec w (slot b) (jumpB l) u n t ∧ Clean s t b xs L z := by
  obtain ⟨a,ea,ha,fa,ia,oa⟩ := lit_spec (k:=slot b) u hw 18 l (by decide) hl
  have gu : Unchanged u a := ⟨ia,oa,fun i hi => fa i (by omega) (by omega)⟩
  obtain ⟨n,hn,t,e,p⟩ := commit_spec hw key fit cp log inp mem (g.trans gu) (ha.trans pc.symm)
  exact ⟨_,Nat.add_le_add_left hn _,t,.seq ea e,p⟩

def advanceB := Block.seq (getB 0 1 18) (.seq (pb [Prim.one 19,Prim.add 18 18 19]) commitPC)
def advanceC := locC 0 1+1+(2+pcCost)
theorem advance_spec (hw : 8 ≤ w) (key : (s.mem 0).toNat = slot b)
    (fit : addr (slot b) 0 1 < 2^w) (cp : checkpoint (host s) b xs v)
    (log : payloadLog (host s) b L) (inp : z.input = v.input) (mem : z.mem = v.mem)
    (g : Unchanged s u) (hl : v.pc+1 < 2^w) (pc : z.pc = v.pc+1) :
    ∃ n ≤ advanceC, ∃ t, SExec w (slot b) advanceB u n t ∧ Clean s t b xs L z := by
  have ku : (u.mem 0).toNat = slot b := by rw [g.2.2 0 (by decide),key]
  obtain ⟨m,hm,a,ea,ia,oa,fa,ha⟩ := get_spec u hw ku fit 18 le_rfl (by decide)
  have hu : (a.mem 18).toNat = v.pc := by
    rw [ha,g.2.2 _ (.inr (addr_ge ..))];exact cp.2.2.2.2.2.1
  have ga : Unchanged u a := ⟨ia,oa,fun i h => fa i (by omega) (by omega)⟩
  let c := PRun [Prim.one 19,Prim.add 18 18 19] a
  have ec : SExec w (slot b) (pb [Prim.one 19,Prim.add 18 18 19]) a 2 c :=
    sexec_pb _ _ _ (psafe_reg _ _ (by intro p h; simp at h; rcases h with rfl|rfl <;> simp [PrimReg]) a)
  have gc : Unchanged a c := by
    refine ⟨rfl,rfl,?_⟩
    intro i hi
    simp [c,PRun,stP,Prim.instr,memStep,show i ≠ 18 by omega,show i ≠ 19 by omega]
  have hc : (c.mem 18).toNat = z.pc := by
    have he : c.mem 18 = a.mem 18 + 1 := by simp [c,PRun,stP,Prim.instr,memStep]
    have ho := MachineLemmas.toNat_one (one_lt_pow_of_ge8 hw)
    rw [he,toNat_add_of_lt _ _ (by rw [hu,ho];exact hl),hu,ho,pc]
  obtain ⟨n,hn,t,e,p⟩ := commit_spec hw key fit cp log inp mem (g.trans (ga.trans gc)) hc
  exact ⟨m+(2+n),by unfold advanceC;omega,t,.seq ea (.seq ec e),p⟩

def branchB (i l : ℕ) := Block.seq (getB 1 i 20) (.branch 20 (jumpB l) advanceB)
def branchC (i l : ℕ) := locC 1 i+1+(2+jumpC l+advanceC)

def target : Instr → ℕ
  | .jmp l | .bltz _ l => l
  | _ => 0

theorem target_code (p : Block) (pc : ℕ) (op : Instr) (h : op ∈ p.code pc) :
    target op ≤ pc+p.size := by
  induction p generalizing pc with
  | skip => simp [Block.code] at h
  | prim a =>
    simp [Block.code] at h
    subst op;cases a <;> simp [Prim.instr,target]
  | seq a b ia ib =>
    simp only [Block.code,List.mem_append] at h
    simp only [Block.size]
    rcases h with h|h
    · have := ia _ h;omega
    · have := ib _ h;omega
  | branch r a b ia ib =>
    simp only [Block.code,List.mem_append,List.mem_singleton] at h
    simp only [Block.size]
    rcases h with ((rfl|h)|rfl)|h
    · simp only [target];omega
    · have := ib _ h;omega
    · simp [target]
    · have := ia _ h;omega
  | loop r x ix =>
    simp only [Block.code,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
    simp only [Block.size]
    rcases h with ((rfl|rfl)|h)|rfl
    · simp only [target];omega
    · simp [target]
    · have := ix _ h;omega
    · simp [target]

theorem build_target (op : Instr) (h : op ∈ RangeTree.RAM.buildProgram) :
    target op ≤ RangeTree.RAM.buildProgram.length := by
  unfold RangeTree.RAM.buildProgram at *
  rw [code_length]
  simpa only [Nat.zero_add] using target_code RangeTree.RAM.buildCmd.emit 0 op h

def Case (P : Program) (op : Instr) (B : Block) (K : ℕ) : Prop :=
  ∀ {w : ℕ} (b : Key) (xs : List ℕ) (L : Locs) (v : Config w)
    (s : State w) (V A : ℕ),
    8 ≤ w → addressFits w (slot b) A → 8 < A →
    (∀ j < V, j < A ∧ Nat.pair 1 j < A) →
    2*(L.length+1)+1 < A →
    checkpoint (host s) b xs v → payloadLog (host s) b L →
    (s.mem 0).toNat = slot b → inputFits w xs → xs.length < A →
    P.length + 1 < 2^w → AccessFits P V v → (∀ i ≥ V, v.mem i = 0) →
    P[v.pc]? = some op → ∃ m ≤ K, ∃ t, SExec w (slot b) B s m t ∧
      Post s t b xs L (DynBrooks.step P (fun _ => 0) v)

theorem case_jump (P : Program) (l : ℕ) (bound : Instr.jmp l ∈ P → l ≤ P.length) :
    Case P (.jmp l) (jumpB l) (jumpC l) := by
  intro w b xs L v s V A hw fit ha _ _ cp log key _ _ hp _ _ fetch
  have hl := bound (List.mem_of_getElem? fetch)
  simp only [DynBrooks.step,fetch]
  exact (jump_spec (u:=s) (z:={v with pc:=l}) hw key (fit 0 (by decide) 1 (by omega)) cp log rfl rfl
    ⟨rfl,rfl,fun _ _ => rfl⟩ l (by omega) rfl) |>.imp fun n h => ⟨h.1,h.2.imp fun _ z => ⟨z.1,z.2.post⟩⟩

theorem case_write (P : Program) (i : ℕ) : Case P (.write i) advanceB advanceC := by
  intro w b xs L v s V A hw fit ha _ _ cp log key _ _ hp _ _ fetch
  have hl : v.pc < P.length := List.getElem?_eq_some_iff.mp fetch |>.choose
  simp only [DynBrooks.step,fetch]
  exact (advance_spec (u:=s) (z:={v with pc:=v.pc+1,output:=v.output ++ [(v.mem i).toNat]}) hw key (fit 0 (by decide) 1 (by omega)) cp log rfl rfl
    ⟨rfl,rfl,fun _ _ => rfl⟩ (by omega) rfl) |>.imp fun n h => ⟨h.1,h.2.imp fun _ z => ⟨z.1,z.2.post⟩⟩

theorem case_branch (P : Program) (i l : ℕ) (bound : Instr.bltz i l ∈ P → l ≤ P.length) :
    Case P (.bltz i l) (branchB i l) (branchC i l) := by
  intro w b xs L v s V A hw fit ha lim _ cp log key _ _ hp acc _ fetch
  have hl := bound (List.mem_of_getElem? fetch)
  have hpc : v.pc < P.length := List.getElem?_eq_some_iff.mp fetch |>.choose
  have hi : i < A := (lim i (acc _ fetch i (by simp [accessed]))).1
  obtain ⟨m,hm,u,eu,iu,ou,fu,hu⟩ := get_spec s hw key (fit 1 (by decide) i hi) 20 (by decide) (by decide)
  have g : Unchanged s u := ⟨iu,ou,fun i h => fu i (by omega) (by omega)⟩
  have val : u.mem 20 = v.mem i := hu.trans (congrFun cp.2.2.2.2.2.2 i)
  simp only [DynBrooks.step,fetch]
  split
  next h =>
    obtain ⟨n,hn,t,et,p⟩ := jump_spec (z:={v with pc:=l}) hw key (fit 0 (by decide) 1 (by omega))
      cp log rfl rfl g l (by omega) rfl
    exact ⟨m+(1+n),by unfold branchC;omega,t,.seq eu (.yes (by rw [val]; exact h) et),p.post⟩
  next h =>
    obtain ⟨n,hn,t,et,p⟩ := advance_spec (z:={v with pc:=v.pc+1}) hw key (fit 0 (by decide) 1 (by omega))
      cp log rfl rfl g (by omega) rfl
    exact ⟨m+(1+n+1),by unfold branchC;omega,t,.seq eu (.no (by rw [val]; simpa using h) et),p.post⟩

def LogSpec (logB : Block) (logC : ℕ) :=
  ∀ {w : ℕ} (s : State w) {b : Key} {L : Locs} {j A : ℕ}, 8 ≤ w →
    (s.mem 0).toNat = slot b → addressFits w (slot b) A → 8 < A → j < A → Nat.pair 1 j < A →
    2*(L.length+1)+1 < A → payloadLog (host s) b L → (s.mem 20).toNat = j →
    ∃ n ≤ logC, ∃ t, SExec w (slot b) logB s n t ∧
    (∃ M, payloadLog (host t) b M ∧ M.take L.length = L ∧ M.length ≤ L.length+1) ∧
    t.input=s.input ∧ t.output=s.output ∧ (∀ i, i < 4 ∨ 22 ≤ i ∧ i < 128 → t.mem i=s.mem i) ∧
    (∀ f i, (f ≠ 1 ∨ i ≠ j) → f ≠ 6 → f ≠ 7 → (f ≠ 0 ∨ i ≠ 7) →
      t.mem (addr (slot b) f i) = s.mem (addr (slot b) f i)) ∧
    t.mem (addr (slot b) 1 j) = s.mem 21

variable {logB : Block} {logC A : ℕ}

def finishB (B : Block) := Block.seq B advanceB

theorem finish_spec (lg : LogSpec logB logC)
    (hw : 8 ≤ w) (key : (s.mem 0).toNat = slot b) (fit : addressFits w (slot b) A)
    (ha : 8 < A) (hj : j < A) (hp : Nat.pair 1 j < A) (hl : 2*(L.length+1)+1 < A)
    (cp : checkpoint (host s) b xs v) (log : payloadLog (host s) b L)
    (g : Unchanged s u) (idx : (u.mem 20).toNat = j)
    (lim : v.pc+1 < 2^w) (zin : z.input = v.input) (zpc : z.pc = v.pc+1)
    (zm : z.mem = Function.update v.mem j (u.mem 21)) :
    ∃ m ≤ logC+advanceC, ∃ t, SExec w (slot b) (finishB logB) u m t ∧ Post s t b xs L z := by
  have ku : (u.mem 0).toNat = slot b := by rw [g.2.2 0 (by decide),key]
  have gu (f i : ℕ) := g.2.2 (addr (slot b) f i) (.inr (addr_ge ..))
  have lu : payloadLog (host u) b L := pl_change (u:=host s) gu log
  obtain ⟨m,hm,a,ea,⟨M,la,pre,len⟩,ia,oa,fa,fr,hit⟩ := lg u hw ku fit ha hj hp hl lu idx
  have ka : (a.mem 0).toNat = slot b := by rw [fa 0 (by decide),ku]
  have keep (f i : ℕ) (h : f ≠ 1) (h6 : f ≠ 6) (h7 : f ≠ 7) (hi : f ≠ 0 ∨ i ≠ 7) :=
    (fr f i (.inl h) h6 h7 hi).trans (gu f i)
  have hdr (i : ℕ) (h : i ≠ 7) := keep 0 i (by decide) (by decide) (by decide) (.inr h)
  have inputkeep (i : ℕ) := keep 2 i (by decide) (by decide) (by decide) (.inl (by decide))
  have dataa : data (host a) (slot b) = z.mem := by
    rw [zm]
    funext i
    change a.mem (addr (slot b) 1 i) = _
    by_cases h : i=j
    · subst i;rw [Function.update_self,hit]
    · rw [Function.update_of_ne h,fr 1 i (.inr h) (by decide) (by decide) (.inl (by decide)),gu]
      exact congrFun cp.2.2.2.2.2.2 i
  have ca : checkpoint (host a) b xs {v with mem:=z.mem} := by
    refine ⟨?_,?_,?_,?_,?_,?_,dataa⟩
    · simpa only [owner,word,host,hdr 0 (by decide)] using cp.1
    · intro i x h;simpa only [word,host,inputkeep] using cp.2.1 i x h
    · simpa only [word,host,hdr 3 (by decide)] using cp.2.2.1
    · simpa only [word,host,hdr 2 (by decide)] using cp.2.2.2.1
    · simpa only [snapshot,word,host,hdr 2 (by decide)] using cp.2.2.2.2.1
    · simpa only [snapshot,word,host,hdr 1 (by decide)] using cp.2.2.2.2.2.1
  obtain ⟨n,hn,t,et,q⟩ := advance_spec (z:=z) hw ka (fit 0 (by decide) 1 (by omega))
    ca la zin rfl (u:=a) ⟨rfl,rfl,fun _ _ => rfl⟩ lim zpc
  obtain ⟨ct,lt,it,ot,ft,ht,rt⟩ := q
  refine ⟨m+n,by omega,t,.seq ea et,ct,⟨M,lt,pre,len⟩,it.trans (ia.trans g.1),ot.trans (oa.trans g.2.1),?_,?_,?_⟩
  · intro i hi;rw [ft i hi,fa i hi,g.2.2 i (.inl hi)]
  · intro i hi h;rw [ht i hi h,hdr i h]
  · intro f i h1 h6 h7 h0;rw [rt f i h1 h6 h7 h0,keep f i h1 h6 h7 (.inl h0)]

def pairGet (i j : ℕ) := Block.seq (getB 1 i 20) (getB 1 j 21)
def pairGetC (i j : ℕ) := locC 1 i+1+(locC 1 j+1)
theorem pairGet_spec (hw : 8 ≤ w) (key : (s.mem 0).toNat = slot b) (fit : addressFits w (slot b) A)
    (cp : checkpoint (host s) b xs v) (i j : ℕ) (hi : i < A) (hj : j < A) :
    ∃ n ≤ pairGetC i j, ∃ u, SExec w (slot b) (pairGet i j) s n u ∧ Unchanged s u ∧
      u.mem 20 = v.mem i ∧ u.mem 21 = v.mem j := by
  obtain ⟨n,hn,a,ea,ia,oa,fa,ha⟩ := get_spec s hw key (fit 1 (by decide) i hi) 20 (by decide) (by decide)
  have ka : (a.mem 0).toNat = slot b := by rw [fa 0 (by decide) (by decide),key]
  obtain ⟨m,hm,c,ec,ic,oc,fc,hc⟩ := get_spec a hw ka (fit 1 (by decide) j hj) 21 (by decide) (by decide)
  refine ⟨n+m,by unfold pairGetC;omega,c,.seq ea ec,⟨ic.trans ia,oc.trans oa,?_⟩,?_,?_⟩
  · intro r hr;rw [fc r (by omega) (by omega),fa r (by omega) (by omega)]
  · rw [fc 20 (by decide) (by decide),ha];exact congrFun cp.2.2.2.2.2.2 i
  · have := addr_ge (slot b) 1 j
    rw [hc,fa _ (by omega) (by omega)]
    exact congrFun cp.2.2.2.2.2.2 j

def destB (i : ℕ) := Block.seq (litB 19 i) (.prim (.copy 20 19))
def destC (i : ℕ) := litC 19 i + 1
theorem dest_spec (k : ℕ) (hw : 8 ≤ w) (s : State w) (i : ℕ) (hi : i < 2^w) :
    ∃ t, SExec w k (destB i) s (destC i) t ∧ Unchanged s t ∧ (t.mem 20).toNat = i ∧ t.mem 21 = s.mem 21 := by
  obtain ⟨n,e,h,f,io,oo⟩ := lit_spec (k:=k) s hw 19 i (by decide) hi
  refine ⟨_,.seq e (.prim (show 20 < 128 by decide) rfl),⟨io,oo,?_⟩,?_,?_⟩
  · intro r hr; simp [put,show r ≠ 20 by omega,f r (by omega) (by omega)]
  · simp [put,h]
  · simp [put,f 21 (by decide) (by decide)]

theorem small_index (fit : addressFits w k A) (hj : j < A) : j < 2^w := by
  have h := fit 1 (by decide) j hj
  have := (Nat.right_le_pair 1 j).trans (Nat.right_le_pair k _)
  unfold addr at h;omega

def Does (P : Program) (op : Instr) := ∃ B K, Case P op B K
theorem case_store (lg : LogSpec logB logC) (P : Program) (i j : ℕ) : Does P (.store i j) := by
  refine ⟨.seq (pairGet i j) (finishB logB),pairGetC i j+(logC+advanceC),?_⟩
  intro w b xs L v s V A hw fit ha lim hl cp log key _ _ hp acc _ fetch
  have hpc : v.pc < P.length := List.getElem?_eq_some_iff.mp fetch |>.choose
  have ai := lim i (acc _ fetch i (by simp [accessed]))
  have aj := lim j (acc _ fetch j (by simp [accessed]))
  have ak := lim _ (acc _ fetch (v.mem i).toNat (by simp [accessed]))
  obtain ⟨m,hm,u,eu,g,ui,uj⟩ := pairGet_spec hw key fit cp i j ai.1 aj.1
  simp only [DynBrooks.step,fetch]
  obtain ⟨n,hn,t,e,p⟩ := finish_spec (z:=v.assign (v.mem i).toNat (v.mem j))
    lg hw key fit ha ak.1 ak.2 hl cp log g (by rw [ui]) (by omega) rfl rfl (by rw [uj];rfl)
  exact ⟨m+n,by omega,t,.seq eu e,p⟩

def binB (i a b : ℕ) (p : Prim) := Block.seq (pairGet a b) (.seq (.prim p) (destB i))
theorem case_binary (lg : LogSpec logB logC) (P : Program) (op : Instr) (i a d : ℕ) (p : Prim)
    (fn : ∀ {w}, BitVec w → BitVec w → BitVec w)
    (ep : ∀ {w} (u : State w), p.eval u = some (put u 21 (fn (u.mem 20) (u.mem 21))))
    (sp : ∀ {w k} (u : State w), PrimSafe k p u)
    (ac : ∀ {w} (v : Config w), i ∈ accessed v op ∧ a ∈ accessed v op ∧ d ∈ accessed v op)
    (st : ∀ {w} (v : Config w), P[v.pc]? = some op → DynBrooks.step P (fun _ => 0) v =
       v.assign i (fn (v.mem a) (v.mem d))) : Does P op := by
  refine ⟨.seq (binB i a d p) (finishB logB),pairGetC a d+(1+destC i)+(logC+advanceC),?_⟩
  intro w b xs L v s V A hw fit ha lim hl cp log key _ _ hp acc _ fetch
  have hpc : v.pc < P.length := List.getElem?_eq_some_iff.mp fetch |>.choose
  have ai := lim i (acc _ fetch i (ac v).1)
  have aa := lim a (acc _ fetch a (ac v).2.1)
  have ad := lim d (acc _ fetch d (ac v).2.2)
  obtain ⟨m,hm,u,eu,g,ua,ud⟩ := pairGet_spec hw key fit cp a d aa.1 ad.1
  let y := put u 21 (fn (u.mem 20) (u.mem 21))
  have ey : SExec w (slot b) (.prim p) u 1 y := .prim (sp u) (ep u)
  have gy : Unchanged u y := by
    refine ⟨rfl,rfl,?_⟩;intro r hr;simp [y,put,show r ≠ 21 by omega]
  obtain ⟨x,ex,gx,xi,xv⟩ := dest_spec (slot b) hw y i (small_index fit ai.1)
  rw [st v fetch]
  obtain ⟨n,hn,t,e,q⟩ := finish_spec (z:=v.assign i (fn (v.mem a) (v.mem d)))
    lg hw key fit ha ai.1 ai.2 hl cp log (g.trans (gy.trans gx)) xi (by omega) rfl rfl
    (by rw [xv];simp [Config.assign,y,put,ua,ud])
  exact ⟨_,Nat.add_le_add (Nat.add_le_add_left (Nat.le_refl (1+destC i)) m |>.trans
    (Nat.add_le_add_right hm _)) hn,t,.seq (.seq eu (.seq ey ex)) e,q⟩

def indirectB (f : ℕ) := Block.seq (.prim (.copy 10 20)) (.seq (indexB f) (.prim (.load 21 12)))
theorem indirect_spec (s : State w) (hw : 8 ≤ w) (key : (s.mem 0).toNat = k)
    (idx : (s.mem 20).toNat = j) (fit : addr k f j < 2^w) :
    ∃ n ≤ 1+(indexC f+1), ∃ t, SExec w k (indirectB f) s n t ∧ Unchanged s t ∧
      t.mem 21 = s.mem (addr k f j) := by
  let y := put s 10 (s.mem 20)
  have ky : (y.mem 0).toNat = k := by simp [y,put,key]
  have iy : (y.mem 10).toNat = j := by simp [y,put,idx]
  obtain ⟨n,hn,t,e,g,h⟩ := index_spec y hw ky iy fit
  refine ⟨1+(n+1),by omega,_,.seq (.prim (show 10 < 128 by decide) rfl)
    (.seq e (.prim (show 21 < 128 by decide) rfl)),⟨g.1,g.2.1,?_⟩,?_⟩
  · intro a ha
    simp only [put,Function.update_of_ne (show a ≠ 21 by omega),g.2.2 a (by omega)]
    simp [y,put,show a ≠ 10 by omega]
  · have := addr_ge k f j
    simp only [put,Function.update_self,h,g.2.2 (addr k f j) (by omega)]
    simp [y,put,show addr k f j ≠ 10 by omega]

theorem case_load (lg : LogSpec logB logC) (P : Program) (i a : ℕ) : Does P (.load i a) := by
  refine ⟨.seq (getB 1 a 20) (.seq (indirectB 1) (.seq (destB i) (finishB logB))),
    locC 1 a+1+(1+(indexC 1+1)+(destC i+(logC+advanceC))),?_⟩
  intro w b xs L v s V A hw fit ha lim hl cp log key _ _ hp acc _ fetch
  have hpc : v.pc < P.length := List.getElem?_eq_some_iff.mp fetch |>.choose
  have ai := lim i (acc _ fetch i (by simp [accessed]))
  have aa := lim a (acc _ fetch a (by simp [accessed]))
  have ak := lim _ (acc _ fetch (v.mem a).toNat (by simp [accessed]))
  obtain ⟨m,hm,u,eu,iu,ou,fu,hu⟩ := get_spec s hw key (fit 1 (by decide) a aa.1) 20 (by decide) (by decide)
  have g : Unchanged s u := ⟨iu,ou,fun i h => fu i (by omega) (by omega)⟩
  have ku : (u.mem 0).toNat = slot b := by rw [g.2.2 0 (by decide),key]
  have val : u.mem 20 = v.mem a := hu.trans (congrFun cp.2.2.2.2.2.2 a)
  obtain ⟨q,hq,y,ey,gy,hy⟩ := indirect_spec u hw ku (congrArg BitVec.toNat val) (fit 1 (by decide) _ ak.1)
  obtain ⟨x,ex,gx,xi,xv⟩ := dest_spec (slot b) hw y i (small_index fit ai.1)
  have vv : x.mem 21 = v.mem (v.mem a).toNat := by
    rw [xv,hy,g.2.2 _ (.inr (addr_ge ..))];exact congrFun cp.2.2.2.2.2.2 _
  simp only [DynBrooks.step,fetch]
  obtain ⟨n,hn,t,e,p⟩ := finish_spec (z:=v.assign i (v.mem (v.mem a).toNat))
    lg hw key fit ha ai.1 ai.2 hl cp log (g.trans (gy.trans gx)) xi (by omega) rfl rfl (by rw [vv];rfl)
  exact ⟨m+(q+(destC i+n)),by omega,t,.seq eu (.seq ey (.seq ex e)),p⟩

def readTest := Block.seq (getB 0 2 20) (.seq (getB 0 3 21) (.prim (.sub 4 20 21)))
def readTestC := locC 0 2+1+(locC 0 3+1+1)

theorem readTest_spec (hw : 8 ≤ w) (key : (s.mem 0).toNat = slot b)
    (fit : addressFits w (slot b) A) (ha : 8 < A)
    (cp : checkpoint (host s) b xs v) (size : xs.length < A) :
    ∃ m ≤ readTestC, ∃ u, SExec w (slot b) readTest s m u ∧ Unchanged s u ∧
      (u.mem 20).toNat = xs.length-v.input.length ∧ (u.mem 4).msb = decide (0 < v.input.length) := by
  obtain ⟨m,hm,a,ea,ia,oa,fa,ha'⟩ := get_spec s hw key (fit 0 (by decide) 2 (by omega)) 20 (by decide) (by decide)
  have ka : (a.mem 0).toNat = slot b := by rw [fa 0 (by decide) (by decide),key]
  obtain ⟨n,hn,c,ec,ic,oc,fc,hc⟩ := get_spec a hw ka (fit 0 (by decide) 3 (by omega)) 21 (by decide) (by decide)
  have cur : (c.mem 20).toNat = xs.length-v.input.length := by
    rw [fc 20 (by decide) (by decide),ha'];exact cp.2.2.2.1
  have len : (c.mem 21).toNat = xs.length := by
    have := addr_ge (slot b) 0 3
    rw [hc,fa _ (by omega) (by omega)];exact cp.2.2.1
  have drop : xs.drop (xs.length-v.input.length) = v.input := by
    rw [← cp.2.2.2.1];exact cp.2.2.2.2.1
  have le := congrArg List.length drop
  rw [List.length_drop] at le
  have sl := index_lt_half (by omega) fit size
  refine ⟨m+(n+1),by unfold readTestC;omega,_,.seq ea (.seq ec (.prim (show 4 < 128 by decide) rfl)),
    ⟨ic.trans ia,oc.trans oa,?_⟩,?_,?_⟩
  · intro i hi; simp [put,show i ≠ 4 by omega,fc i (by omega) (by omega),fa i (by omega) (by omega)]
  · simp [put,cur]
  · simp only [put,Function.update_self]
    rw [msb_sub_lt (by omega) _ _ (by omega) (by omega),cur,len]
    apply decide_eq_decide.mpr;omega

def bumpB := Block.seq (getB 0 2 18) (.seq (pb [Prim.one 19,Prim.add 18 18 19]) (putB 0 2 18))
def bumpC := locC 0 2+1+(2+(locC 0 2+1))

theorem bump_spec (hw : 8 ≤ w) (key : (s.mem 0).toNat = k)
    (fit : addr k 0 2 < 2^w) (idx : (s.mem (addr k 0 2)).toNat = j) (hj : j+1 < 2^w) :
    ∃ n ≤ bumpC, ∃ t, SExec w k bumpB s n t ∧
    t.input = s.input ∧ t.output = s.output ∧
    (∀ i, (i < 4 ∨ 20 ≤ i) → i ≠ addr k 0 2 → t.mem i = s.mem i) ∧
    (t.mem (addr k 0 2)).toNat = j+1 := by
  obtain ⟨m,hm,a,ea,ia,oa,fa,ha⟩ := get_spec s hw key fit 18 le_rfl (by decide)
  let c := PRun [Prim.one 19,Prim.add 18 18 19] a
  have ec : SExec w k (pb [Prim.one 19,Prim.add 18 18 19]) a 2 c :=
    sexec_pb _ _ _ (psafe_reg _ _ (by intro p h; simp at h; rcases h with rfl|rfl <;> simp [PrimReg]) a)
  have fc (i : ℕ) (h : i < 4 ∨ 20 ≤ i) : c.mem i = s.mem i := by
    simp [c,PRun,stP,Prim.instr,memStep,show i ≠ 18 by omega,show i ≠ 19 by omega,fa i (by omega) (by omega)]
  have hc : (c.mem 18).toNat = j+1 := by
    have he : c.mem 18 = a.mem 18 + 1 := by simp [c,PRun,stP,Prim.instr,memStep]
    have ho := MachineLemmas.toNat_one (one_lt_pow_of_ge8 hw)
    rw [he,toNat_add_of_lt _ _ (by rw [ha,idx,ho];exact hj),ha,idx,ho]
  obtain ⟨n,hn,t,et,it,ot,ft,ht⟩ := store_spec c hw (by rw [fc 0 (by decide),key]) fit (by decide) 18 le_rfl
  refine ⟨m+(2+n),by unfold bumpC;omega,t,.seq ea (.seq ec et),it.trans ia,ot.trans oa,?_,?_⟩
  · intro i hi h; rw [ft i (by omega) h,fc i hi]
  · rw [ht,hc]

def consumeB := Block.seq (indirectB 2) bumpB
def consumeC := 1+(indexC 2+1)+bumpC
theorem consume_spec (hw : 8 ≤ w) (key : (s.mem 0).toNat = slot b)
    (fit : addressFits w (slot b) A) (ha : 8 < A)
    (cp : checkpoint (host s) b xs v) (log : payloadLog (host s) b L) (size : xs.length < A)
    {x : ℕ} {rest : List ℕ} (read : v.input = x::rest) (g : Unchanged s u)
    (idx : (u.mem 20).toNat = xs.length-v.input.length) :
    ∃ n ≤ consumeC, ∃ t, SExec w (slot b) consumeB u n t ∧
    checkpoint (host t) b xs {v with input:=rest} ∧ payloadLog (host t) b L ∧
    t.input=s.input ∧ t.output=s.output ∧ (∀ i, i < 4 ∨ 22 ≤ i ∧ i < 128 → t.mem i=s.mem i) ∧
    (∀ a i, a ≠ 0 ∨ i ≠ 2 → t.mem (addr (slot b) a i) = s.mem (addr (slot b) a i)) ∧
    t.mem 21 = BitVec.ofNat w x := by
  let j := xs.length-v.input.length
  have drop : xs.drop j = x::rest := by
    unfold j;rw [← cp.2.2.2.1];exact cp.2.2.2.2.1.trans read
  have len := congrArg List.length drop
  rw [List.length_drop,List.length_cons] at len
  have hj : j < xs.length := by omega
  have jrest : j+1 = xs.length-rest.length := by omega
  have tail : xs.drop (j+1) = rest := by rw [← List.drop_drop,drop];rfl
  have hx : xs[j]? = some x := by rw [← List.head?_drop,drop];rfl
  have ku : (u.mem 0).toNat = slot b := by rw [g.2.2 0 (by decide),key]
  obtain ⟨m,hm,a,ea,ga,va⟩ := indirect_spec u hw ku (j:=j) idx (fit 2 (by decide) j (by omega))
  have gg := g.trans ga
  have ka : (a.mem 0).toNat = slot b := by rw [gg.2.2 0 (by decide),key]
  have aj : (a.mem (addr (slot b) 0 2)).toNat = j := by rw [gg.2.2 _ (.inr (addr_ge ..))]; exact cp.2.2.2.1
  obtain ⟨n,hn,t,et,it,ot,ft,ht⟩ := bump_spec hw ka (fit 0 (by decide) 2 (by omega)) aj
    (small_index fit (by omega))
  have keep (f i : ℕ) (h : f ≠ 0 ∨ i ≠ 2) :
      t.mem (addr (slot b) f i) = s.mem (addr (slot b) f i) := by
    have := addr_ge (slot b) f i
    rw [ft _ (by omega) (by intro eq;rw [addr_eq_iff] at eq;omega),gg.2.2 _ (.inr this)]
  have kp (f i : ℕ) (h : f ≠ 0) := keep f i (.inl h)
  have hdr (i : ℕ) (h : i ≠ 2) := keep 0 i (.inr h)
  refine ⟨m+n,by unfold consumeC;omega,t,.seq ea et,?_,?_,it.trans gg.1,ot.trans gg.2.1,?_,keep,?_⟩
  · refine ⟨?_,?_,?_,ht.trans jrest,?_,?_,?_⟩
    · simpa only [owner,word,host,hdr 0 (by decide)] using cp.1
    · intro i y h;simpa only [word,host,kp 2 _ (by decide)] using cp.2.1 i y h
    · simpa only [word,host,hdr 3 (by decide)] using cp.2.2.1
    · simpa only [snapshot,word,host,ht] using tail
    · simpa only [snapshot,word,host,hdr 1 (by decide)] using cp.2.2.2.2.2.1
    · exact (show data (host t) (slot b) = data (host s) (slot b) from funext fun i => kp 1 i (by decide)).trans cp.2.2.2.2.2.2
  · obtain ⟨l,nd,entries,cover,tailzero,back⟩ := log
    refine ⟨?_,nd,?_,?_,?_,?_⟩
    · simpa only [word,host,hdr 7 (by decide)] using l
    · intro i f c h;simp only [word,host,kp 6 _ (by decide),kp 7 _ (by decide)];exact entries i f c h
    · intro f i lo hi ne;exact cover f i lo hi (fun e => ne ((kp f i (by omega)).trans e))
    · intro i hi;exact (kp 6 i (by decide)).trans (tailzero i hi)
    · intro i ne;exact back i (fun eq => ne ((kp 7 i (by decide)).trans eq))
  · intro i hi;rw [ft i (by omega) (by have := addr_ge (slot b) 0 2;omega),gg.2.2 i (.inl hi)]
  · rw [ft 21 (by decide) (by have := addr_ge (slot b) 0 2;omega),va,g.2.2 _ (.inr (addr_ge ..))]
    have hxs := cp.2.1 j x hx
    simp only [word,host,Nat.zero_add] at hxs
    rw [← hxs]; simp

theorem case_read (lg : LogSpec logB logC) (P : Program) (i : ℕ) : Does P (.read i) := by
  refine ⟨.seq readTest (.branch 4 (.seq consumeB (.seq (destB i) (finishB logB))) .skip),
    readTestC+(2+consumeC+(destC i+(logC+advanceC))),?_⟩
  intro w b xs L v s V A hw fit ha lim hl cp log key _ sz hp acc _ fetch
  have hpc : v.pc < P.length := List.getElem?_eq_some_iff.mp fetch |>.choose
  have ai := lim i (acc _ fetch i (by simp [accessed]))
  obtain ⟨m,hm,u,eu,g,idx,test⟩ := readTest_spec hw key fit ha cp sz
  cases read : v.input with
  | nil =>
    simp only [DynBrooks.step,fetch,read]
    have frame (a j : ℕ) := g.2.2 (addr (slot b) a j) (.inr (addr_ge ..))
    refine ⟨m+(1+0+1),by omega,u,.seq eu (.no (by simp [test,read]) (.skip u)),
      cp_change (u:=host s) frame cp,⟨L,pl_change (u:=host s) frame log,by simp,by omega⟩,
      g.1,g.2.1,fun j h => g.2.2 j (.inl h),fun j _ _ => frame 0 j,fun f j _ _ _ _ => frame f j⟩
  | cons x rest =>
    obtain ⟨n,hn,a,ea,ca,la,ia,oa,fa,fr,va⟩ := consume_spec hw key fit ha cp log sz read g idx
    obtain ⟨y,ey,gy,yi,yv⟩ := dest_spec (slot b) hw a i (small_index fit ai.1)
    have ka : (a.mem 0).toNat = slot b := by rw [fa 0 (by decide),key]
    obtain ⟨q,hq,t,et,p⟩ := finish_spec (z:={v.assign i (BitVec.ofNat w x) with input:=rest})
      lg hw ka fit ha ai.1 ai.2 hl ca la gy yi (show v.pc+1 < 2^w by omega) rfl rfl (by rw [yv,va];rfl)
    obtain ⟨ct,lt,it,ot,ft,ht,rt⟩ := p
    simp only [DynBrooks.step,fetch,read]
    refine ⟨m+(1+(n+(destC i+q))),by omega,t,.seq eu (.yes (by simp [test,read]) (.seq ea (.seq ey et))),
      ct,lt,it.trans ia,ot.trans oa,fun j h => (ft j h).trans (fa j h),?_,?_⟩
    · intro j h ne;rw [ht j h ne,fr 0 j (.inr (by omega))]
    · intro f j h1 h6 h7 h0;rw [rt f j h1 h6 h7 h0,fr f j (.inl h0)]

theorem case_prim (lg : LogSpec logB logC) (P : Program) (p : Prim) : Does P p.instr := by
  cases p with
  | read i => exact case_read lg P i
  | write i => exact ⟨_,_,case_write P i⟩
  | load i a => exact case_load lg P i a
  | store i a => exact case_store lg P i a
  | one i =>
    exact case_binary lg P (Prim.one i).instr i i i (.one 21)
      (fun {_} x y => 1) (fun _ => rfl) (fun _ => (show 21 < 128 by decide))
      (by intro w v;simp [Prim.instr,accessed])
      (by intro w v h; simp only [DynBrooks.step,h,Prim.instr] <;> simp)
  | copy i a =>
    exact case_binary lg P (Prim.copy i a).instr i a a (.copy 21 20)
      (fun {_} x y => x) (fun _ => rfl) (fun _ => (show 21 < 128 by decide))
      (by intro w v;simp [Prim.instr,accessed])
      (by intro w v h; simp only [DynBrooks.step,h,Prim.instr] <;> simp)
  | add i a d =>
    exact case_binary lg P (Prim.add i a d).instr i a d (.add 21 20 21)
      (fun {_} x y => x + y) (fun _ => rfl) (fun _ => (show 21 < 128 by decide))
      (by intro w v;simp [Prim.instr,accessed])
      (by intro w v h; simp only [DynBrooks.step,h,Prim.instr] <;> simp)
  | sub i a d =>
    exact case_binary lg P (Prim.sub i a d).instr i a d (.sub 21 20 21)
      (fun {_} x y => x - y) (fun _ => rfl) (fun _ => (show 21 < 128 by decide))
      (by intro w v;simp [Prim.instr,accessed])
      (by intro w v h; simp only [DynBrooks.step,h,Prim.instr] <;> simp)
  | mul i a d =>
    exact case_binary lg P (Prim.mul i a d).instr i a d (.mul 21 20 21)
      (fun {_} x y => x * y) (fun _ => rfl) (fun _ => (show 21 < 128 by decide))
      (by intro w v;simp [Prim.instr,accessed])
      (by intro w v h; simp only [DynBrooks.step,h,Prim.instr] <;> simp)
  | div i a d =>
    exact case_binary lg P (Prim.div i a d).instr i a d (.div 21 20 21)
      (fun {_} x y => x.udiv y) (fun _ => rfl) (fun _ => (show 21 < 128 by decide))
      (by intro w v;simp [Prim.instr,accessed])
      (by intro w v h; simp only [DynBrooks.step,h,Prim.instr] <;> simp)
  | mod i a d =>
    exact case_binary lg P (Prim.mod i a d).instr i a d (.mod 21 20 21)
      (fun {_} x y => x.umod y) (fun _ => rfl) (fun _ => (show 21 < 128 by decide))
      (by intro w v;simp [Prim.instr,accessed])
      (by intro w v h; simp only [DynBrooks.step,h,Prim.instr] <;> simp)
  | shift i a d =>
    exact case_binary lg P (Prim.shift i a d).instr i a d (.shift 21 20 21)
      (fun {_} x y => x <<< y.toNat) (fun _ => rfl) (fun _ => (show 21 < 128 by decide))
      (by intro w v;simp [Prim.instr,accessed])
      (by intro w v h; simp only [DynBrooks.step,h,Prim.instr] <;> simp)

theorem code_cases (lg : LogSpec logB logC) (B : Block) :
    ∀ op ∈ B.code 0, Does (B.code 0) op := by
  have bound (op : Instr) (h : op ∈ B.code 0) : target op ≤ (B.code 0).length := by
    rw [code_length]
    simpa only [Nat.zero_add] using target_code B 0 op h
  have visit (b : Block) (pc : ℕ) (op : Instr) (h : op ∈ b.code pc)
      (mem : op ∈ B.code 0) : Does (B.code 0) op := by
    induction b generalizing pc with
    | skip => simp [Block.code] at h
    | prim a =>
      simp [Block.code] at h; subst op
      exact case_prim lg _ a
    | seq x y ix iy =>
      simp only [Block.code,List.mem_append] at h
      rcases h with h|h
      · exact ix _ h
      · exact iy _ h
    | branch r x y ix iy =>
      simp only [Block.code,List.mem_append,List.mem_singleton] at h
      rcases h with ((rfl|h)|rfl)|h
      · exact ⟨_,_,case_branch _ _ _ (bound _)⟩
      · exact iy _ h
      · exact ⟨_,_,case_jump _ _ (bound _)⟩
      · exact ix _ h
    | loop r x ix =>
      simp only [Block.code,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with ((rfl|rfl)|h)|rfl
      · exact ⟨_,_,case_branch _ _ _ (bound _)⟩
      · exact ⟨_,_,case_jump _ _ (bound _)⟩
      · exact ix _ h
      · exact ⟨_,_,case_jump _ _ (bound _)⟩
  exact fun op h => visit B 0 op h h

theorem Case.weaken {P : Program} {op : Instr} {B : Block} {K J : ℕ}
    (p : Case P op B K) (h : K ≤ J) : Case P op B J := by
  intro w b xs L v s V A hw fit ha lim hl cp log key inp sz hp acc tail fetch
  obtain ⟨n,hn,e⟩ := p b xs L v s V A hw fit ha lim hl cp log key inp sz hp acc tail fetch
  exact ⟨n,hn.trans h,e⟩

theorem all_cases (P : Program) (h : ∀ op ∈ P, Does P op) :
    ∃ emit K, InstrCases P emit K := by
  classical
  have aux (l : List Instr) (sub : l ⊆ P) :
      ∃ (emit : Instr → Block) (K : ℕ), ∀ op ∈ l, Case P op (emit op) K := by
    induction l with
    | nil => exact ⟨fun _ => .skip,0,by simp⟩
    | cons x xs ih =>
      obtain ⟨B,K,g⟩ := h x (sub (by simp))
      obtain ⟨emit,J,f⟩ := ih (fun _ t => sub (List.mem_cons_of_mem _ t))
      refine ⟨fun op => if op=x then B else emit op,max K J,?_⟩
      intro op hop
      by_cases e : op=x
      · subst op;simpa using g.weaken (le_max_left K J)
      · simp only [if_neg e];exact Case.weaken (P:=P) (op:=op) (B:=emit op) (K:=J) (fun {w} => @f op ((List.mem_cons.mp hop).resolve_left e) w) (le_max_right K J)
  obtain ⟨emit,K,g⟩ := aux P (by exact fun _ h => h)
  refine ⟨emit,K,?_⟩
  intro w b xs L v s V A hw fit ha lim hl cp log key inp sz hp acc tail op fetch
  exact g op (List.mem_of_getElem? fetch) b xs L v s V A hw fit ha lim hl cp log key inp sz hp acc tail fetch

theorem all_block_cases (lg : LogSpec logB logC) (B : Block) :
    ∃ emit K, InstrCases (B.code 0) emit K := all_cases _ (code_cases lg B)
end DynApproxIdx.Main.SchedT34
namespace DynApproxIdx.Main.SchedT34
open DynBrooks NativeDyadicScheduler SchedLib MachineLemmas
open RangeTree.RAM (State Prim Block put)
variable {w k f j : ℕ}
set_option maxHeartbeats 1400000

private def WriteAt (s t : State w) (a : ℕ) (x : BitVec w) :=
  t.input = s.input ∧ t.output = s.output ∧ t.mem a = x ∧
  ∀ i, i < 4 ∨ 18 ≤ i → i ≠ a → t.mem i = s.mem i

private def saveB (f r : ℕ) := Block.seq (indexB f) (.prim (.store 12 r))

private theorem save_spec (s : State w) (hw : 8 ≤ w) (key : (s.mem 0).toNat = k)
    (fit : addr k f j < 2^w) (hf : f ≤ 7) (r : ℕ) (hr : 18 ≤ r)
    (idx : (s.mem 10).toNat = j) :
    ∃ n ≤ indexC f+1, ∃ t, SExec w k (saveB f r) s n t ∧ WriteAt s t (addr k f j) (s.mem r) := by
  obtain ⟨n,hn,t,et,g,h⟩ := index_spec s hw key idx fit
  have safe : PrimSafe k (.store 12 r) t := Or.inr (h.symm ▸ inSlot_addr hf)
  refine ⟨n+1,by omega,_,.seq et (.prim safe rfl),g.1,g.2.1,?_,?_⟩
  · simp [put,h,g.2.2 r (.inr hr)]
  · intro i hi ne; simp [put,h,ne,g.2.2 i hi]

private theorem WriteAt.pre {u s t : State w} {a r : ℕ} (hr : 18 ≤ r)
    (g : Guard u s) (h : WriteAt s t a (s.mem r)) :
    WriteAt u t a (u.mem r) :=
  ⟨h.1.trans g.1,h.2.1.trans g.2.1,h.2.2.1.trans (g.2.2 _ (.inr hr)),
   fun i hi ne => (h.2.2.2 i hi ne).trans (g.2.2 i hi)⟩

private theorem WriteAt.reg {s t : State w} {a : ℕ} {x : BitVec w}
    (h : WriteAt s t a x) (ha : 128 ≤ a) (i : ℕ) (hi : i < 4 ∨ 18 ≤ i) (hu : i < 128) :
    t.mem i = s.mem i := h.2.2.2 i hi (by omega)

private def markIndex := pairP 10 19 20 17

private theorem markIndex_spec (s : State w) (hw : 8 ≤ w) (idx : (s.mem 20).toNat = j)
    (one : (s.mem 19).toNat = 1) (fit : Nat.pair 1 j < 2^w) :
    ∃ n ≤ 6, ∃ t, SExec w k markIndex s n t ∧ Guard s t ∧ (t.mem 10).toNat = Nat.pair 1 j := by
  obtain ⟨t,n,e,hn,h,f,i,o⟩ := pairP_sexec (k:=k) (out:=10) (t:=17)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) s one idx fit
  exact ⟨n,hn,t,e,⟨i,o,fun a ha => f a (by omega) (by omega)⟩,h⟩

private def payloadB := Block.seq (.prim (.copy 10 20)) (saveB 1 21)

private theorem payload_spec (s : State w) (hw : 8 ≤ w) (key : (s.mem 0).toNat = k)
    (idx : (s.mem 20).toNat = j) (fit : addr k 1 j < 2^w) :
    ∃ n ≤ 1+(indexC 1+1), ∃ t, SExec w k payloadB s n t ∧ WriteAt s t (addr k 1 j) (s.mem 21) := by
  let u := put s 10 (s.mem 20)
  have g : Guard s u := ⟨rfl,rfl,by intro i hi; simp [u,put,show i ≠ 10 by omega]⟩
  have uk : (u.mem 0).toNat = k := by rw [g.2.2 0 (by decide),key]
  have ui : (u.mem 10).toNat = j := by simp [u,put,idx]
  obtain ⟨n,hn,t,e,h⟩ := save_spec u hw uk fit (by decide) 21 (by decide) ui
  have ec : SExec w k (.prim (.copy 10 20)) s 1 u := .prim (by simp [PrimSafe]) rfl
  exact ⟨_,by omega,t,.seq ec e,WriteAt.pre (by decide) g h⟩

end DynApproxIdx.Main.SchedT34
namespace DynApproxIdx.Main.SchedT34
open DynBrooks NativeDyadicScheduler SchedLib MachineLemmas
open RangeTree.RAM (State Prim Block put)
variable {w k f j : ℕ}
set_option maxHeartbeats 1400000

private def askB := Block.seq (.prim (.one 19))
  (.seq markIndex (.seq (indexB 7) (pb [.load 4 12,.div 7 4 4,.sub 7 7 19])))
private def askC := 1+(6+(indexC 7+3))

private theorem ask_spec (s : State w) (hw : 8 ≤ w) (key : (s.mem 0).toNat = k)
    (idx : (s.mem 20).toNat = j) (fit : addr k 7 (Nat.pair 1 j) < 2^w) :
    ∃ n ≤ askC, ∃ t, SExec w k askB s n t ∧ t.input=s.input ∧ t.output=s.output ∧
      (∀ i, i < 4 ∨ 20 ≤ i → t.mem i = s.mem i) ∧ (t.mem 19).toNat = 1 ∧
      (t.mem 7).msb = decide (s.mem (addr k 7 (Nat.pair 1 j)) = 0) := by
  let a := put s 19 1
  have ea : SExec w k (.prim (.one 19)) s 1 a := .prim (by simp [PrimSafe]) rfl
  have fa (i : ℕ) (h : i < 4 ∨ 20 ≤ i) : a.mem i = s.mem i := by simp [a,put,show i ≠ 19 by omega]
  have one : (a.mem 19).toNat = 1 := by
    change ((Function.update s.mem 19 1) 19).toNat = 1
    rw [val_update_self]; exact toNat_one (one_lt_pow_of_ge8 hw)
  have small : Nat.pair 1 j < 2^w := by
    have := (Nat.right_le_pair 7 (Nat.pair 1 j)).trans (Nat.right_le_pair k _)
    unfold addr at fit;omega
  obtain ⟨m,hm,b,eb,gb,mb⟩ := markIndex_spec (k:=k) a hw (by rw [fa 20 (by decide),idx]) one small
  obtain ⟨n,hn,c,ec,gc,mc⟩ := index_spec b hw
    (by rw [gb.2.2 0 (by decide),fa 0 (by decide),key]) mb fit
  have g := gb.trans gc
  have fc (i : ℕ) (hi : i < 4 ∨ 20 ≤ i) : c.mem i = s.mem i :=
    (g.2.2 i (by omega)).trans (fa i hi)
  have v19 : (c.mem 19).toNat = 1 := by rw [g.2.2 19 (by decide),one]
  have ed := sexec_pb k [.load 4 12,.div 7 4 4,.sub 7 7 19] c
    ⟨by simp [PrimSafe],by simp [PrimSafe],by simp [PrimSafe],trivial⟩
  refine ⟨_,?_,_,.seq ea (.seq eb (.seq ec ed)),g.1,g.2.1,?_,?_,?_⟩
  · unfold askC; simp only [List.length_cons,List.length_nil];omega
  · intro i hi
    simp [PRun,stP,Prim.instr,memStep,Function.update_apply,show i ≠ 4 by omega,show i ≠ 7 by omega,fc i hi]
  · simp [PRun,stP,Prim.instr,memStep,Function.update_apply,v19]
  · have ha := addr_ge k 7 (Nat.pair 1 j)
    simp only [PRun,stP,Prim.instr,memStep,Function.update_apply,if_true,
      if_neg (show (19:ℕ) ≠ 4 by decide),if_neg (show (19:ℕ) ≠ 7 by decide),mc,fc _ (.inr (by exact le_trans (by decide : 20 ≤ 128) ha))]
    generalize s.mem (addr k 7 (Nat.pair 1 j)) = x
    have big : 128 ≤ 2^(w-1) := Nat.pow_le_pow_right (show 2 > 0 by decide) (show 7 ≤ w-1 by omega)
    have h : (BitVec.udiv x x).toNat = if x = 0 then 0 else 1 := by
      rw [toNat_udiv]
      split
      · rename_i eq;simp [eq]
      · rename_i ne; exact Nat.div_self (Nat.pos_of_ne_zero (fun h => ne (BitVec.eq_of_toNat_eq h)))
    rw [msb_sub_lt (by omega) _ _ (by rw [h];split <;>omega) (by omega),h,v19]
    split <;> simp_all
end DynApproxIdx.Main.SchedT34
namespace DynApproxIdx.Main.SchedT34
open DynBrooks NativeDyadicScheduler SchedLib MachineLemmas
open RangeTree.RAM (State Prim Block put)
variable {w k f j : ℕ}
set_option maxHeartbeats 1400000
private def SlotFrame (k : ℕ) (s t : State w) (x : ℕ) (j : ℕ) :=
  t.input=s.input ∧ t.output=s.output ∧
  (∀ i, i < 4 ∨ 20 ≤ i ∧ i < 128 → t.mem i = s.mem i) ∧
  ∀ a, 128 ≤ a → a ≠ addr k 6 (2*x) → a ≠ addr k 6 (2*x+1) →
    a ≠ addr k 7 (Nat.pair 1 j) → a ≠ addr k 0 7 → t.mem a = s.mem a

private theorem fit_idx {A : ℕ} (fit : addressFits w k A) {x : ℕ} (hx : x < A) :
    x < 2^w := by
  have h := fit 0 (by decide) x hx
  have := (Nat.right_le_pair 0 x).trans (Nat.right_le_pair k _)
  unfold addr at h;omega

private def write6 (odd : Bool) :=
  Block.seq (if odd then pb [.add 10 18 18,.add 10 10 19] else pb [.add 10 18 18])
    (saveB 6 (if odd then 20 else 19))

private theorem write6_spec {x : ℕ} (s : State w) (hw : 8 ≤ w) (key : (s.mem 0).toNat = k)
    (len : (s.mem 18).toNat = x) (one : (s.mem 19).toNat = 1)
    (odd : Bool) (fit : addr k 6 (2*x+odd.toNat) < 2^w) :
    ∃ n ≤ 2+(indexC 6+1), ∃ t, SExec w k (write6 odd) s n t ∧
      WriteAt s t (addr k 6 (2*x+odd.toNat)) (s.mem (if odd then 20 else 19)) := by
  have h : 2*x+odd.toNat < 2^w := by
    have := (Nat.right_le_pair 6 (2*x+odd.toNat)).trans (Nat.right_le_pair k _)
    unfold addr at fit;omega
  have twice : (s.mem 18+s.mem 18).toNat = 2*x := by
    rw [toNat_add_of_lt _ _ (by omega),len];omega
  cases odd
  · have e := sexec_pb k [.add 10 18 18] s ⟨by simp [PrimSafe],trivial⟩
    let u := PRun [.add 10 18 18] s
    have g : Guard s u := ⟨rfl,rfl,by intro i hi; simp [u,PRun,stP,Prim.instr,memStep,Function.update_apply,show i ≠ 10 by omega]⟩
    have idx : (u.mem 10).toNat = 2*x+false.toNat := by
      simp [u,PRun,stP,Prim.instr,memStep,Function.update_apply,twice]
    obtain ⟨n,hn,t,et,f⟩ := save_spec u hw (by rw [g.2.2 0 (by decide),key]) fit (by decide) 19 (by decide) idx
    exact ⟨1+n,by omega,t,.seq e et,WriteAt.pre (by decide) g f⟩
  · have e := sexec_pb k [.add 10 18 18,.add 10 10 19] s ⟨by simp [PrimSafe],by simp [PrimSafe],trivial⟩
    let u := PRun [.add 10 18 18,.add 10 10 19] s
    have g : Guard s u := ⟨rfl,rfl,by intro i hi; simp [u,PRun,stP,Prim.instr,memStep,Function.update_apply,show i ≠ 10 by omega]⟩
    have idx : (u.mem 10).toNat = 2*x+true.toNat := by
      simp only [u,PRun,stP,Prim.instr,memStep,Function.update_apply,if_true,
        if_neg (show (19 : ℕ) ≠ 10 by decide)]
      rw [toNat_add_of_lt _ _ (by simp at h;omega),twice,one]
      rfl
    obtain ⟨n,hn,t,et,f⟩ := save_spec u hw (by rw [g.2.2 0 (by decide),key]) fit (by decide) 20 (by decide) idx
    exact ⟨2+n,by omega,t,.seq e et,WriteAt.pre (by decide) g f⟩
end DynApproxIdx.Main.SchedT34
namespace DynApproxIdx.Main.SchedT34
open DynBrooks NativeDyadicScheduler SchedLib MachineLemmas
open RangeTree.RAM (State Prim Block put)
variable {w k f j : ℕ}
set_option maxHeartbeats 1400000

private def stampB := Block.seq (.prim (.add 18 18 19)) (.seq markIndex (saveB 7 18))

private theorem stamp_spec {x : ℕ} (s : State w) (hw : 8 ≤ w) (key : (s.mem 0).toNat = k)
    (idx : (s.mem 20).toNat = j) (len : (s.mem 18).toNat = x) (one : (s.mem 19).toNat = 1)
    (fit : addr k 7 (Nat.pair 1 j) < 2^w) (room : x+1 < 2^w) :
    ∃ n ≤ 1+(6+(indexC 7+1)), ∃ t, SExec w k stampB s n t ∧
      t.input = s.input ∧ t.output = s.output ∧ (t.mem 18).toNat = x+1 ∧
      (t.mem (addr k 7 (Nat.pair 1 j))).toNat = x+1 ∧
      ∀ i, i < 4 ∨ 19 ≤ i → i ≠ addr k 7 (Nat.pair 1 j) → t.mem i = s.mem i := by
  let u := put s 18 (s.mem 18 + s.mem 19)
  have e : SExec w k (.prim (.add 18 18 19)) s 1 u := .prim (by simp [PrimSafe]) rfl
  have fu (i : ℕ) (hi : i < 4 ∨ 19 ≤ i) : u.mem i = s.mem i := by simp [u,put,show i ≠ 18 by omega]
  have h : (u.mem 18).toNat = x+1 := by
    change ((Function.update s.mem 18 (s.mem 18+s.mem 19)) 18).toNat = _
    rw [val_update_self,toNat_add_of_lt _ _ (by omega),len,one]
  have small : Nat.pair 1 j < 2^w := by
    have := (Nat.right_le_pair 7 (Nat.pair 1 j)).trans (Nat.right_le_pair k _)
    unfold addr at fit;omega
  obtain ⟨m,hm,v,ev,g,y⟩ := markIndex_spec (k:=k) u hw (by rw [fu 20 (by decide),idx])
    (by rw [fu 19 (by decide),one]) small
  obtain ⟨n,hn,t,et,f⟩ := save_spec v hw
    (by rw [g.2.2 0 (by decide),fu 0 (by decide),key]) fit (by decide) 18 (by decide) y
  have wri := WriteAt.pre (by decide) g f
  refine ⟨1+(m+n),by omega,t,.seq e (.seq ev et),wri.1,wri.2.1,?_,?_,?_⟩
  · rw [wri.reg (addr_ge ..) 18 (by decide) (by decide),h]
  · rw [wri.2.2.1,h]
  · intro i hi ne; rw [wri.2.2.2 i (by omega) ne,fu i hi]
end DynApproxIdx.Main.SchedT34
namespace DynApproxIdx.Main.SchedT34
open DynBrooks NativeDyadicScheduler SchedLib MachineLemmas
open RangeTree.RAM (State Prim Block put)
variable {w k f j : ℕ}
set_option maxHeartbeats 1400000
private def freshB := Block.seq (getB 0 7 18)
  (.seq (write6 false) (.seq (write6 true) (.seq stampB (putB 0 7 18))))
private def freshC := (locC 0 7+1)+((2+(indexC 6+1))+((2+(indexC 6+1))+
  ((1+(6+(indexC 7+1)))+(locC 0 7+1))))

private theorem fresh_spec {x A : ℕ} (s : State w) (hw : 8 ≤ w) (key : (s.mem 0).toNat = k)
    (idx : (s.mem 20).toNat = j) (one : (s.mem 19).toNat = 1)
    (fit : addressFits w k A) (ha : 8 < A) (hp : Nat.pair 1 j < A) (hl : 2*(x+1)+1 < A)
    (len : (s.mem (addr k 0 7)).toNat = x) :
    ∃ n ≤ freshC, ∃ t, SExec w k freshB s n t ∧ SlotFrame k s t x j ∧
      (t.mem (addr k 6 (2*x))).toNat = 1 ∧ (t.mem (addr k 6 (2*x+1))).toNat = j ∧
      (t.mem (addr k 7 (Nat.pair 1 j))).toNat = x+1 ∧ (t.mem (addr k 0 7)).toNat = x+1 := by
  have h0 := fit 0 (by decide) 7 (by omega)
  have g0 := addr_ge k 0 7
  have g6 := addr_ge k 6 (2*x)
  have g61 := addr_ge k 6 (2*x+1)
  have g7 := addr_ge k 7 (Nat.pair 1 j)
  obtain ⟨n1,h1,a,ea,ia,oa,fa,va⟩ := get_spec s hw key h0 18 (by decide) (by decide)
  have ra (i : ℕ) (hi : i < 4 ∨ 19 ≤ i) : a.mem i = s.mem i := fa _ (by omega) (by omega)
  have a18 : (a.mem 18).toNat = x := by rw [va,len]
  have a19 : (a.mem 19).toNat = 1 := by rw [ra 19 (by decide),one]
  obtain ⟨n2,h2,b,eb,wb⟩ := write6_spec a hw (by rw [ra 0 (by decide),key]) a18 a19 false
    (fit 6 (by decide) _ (by simp;omega))
  change WriteAt a b (addr k 6 (2*x)) (a.mem 19) at wb
  have rb := wb.reg g6
  have b18 : (b.mem 18).toNat = x := by rw [rb 18 (by decide) (by decide),a18]
  have b19 : (b.mem 19).toNat = 1 := by rw [rb 19 (by decide) (by decide),a19]
  have b0 : (b.mem 0).toNat = k := by rw [rb 0 (by decide) (by decide),ra 0 (by decide),key]
  obtain ⟨n3,h3,c,ec,wc⟩ := write6_spec b hw b0 b18 b19 true
    (fit 6 (by decide) _ (by simp;omega))
  change WriteAt b c (addr k 6 (2*x+1)) (b.mem 20) at wc
  have rc := wc.reg g61
  have b20 : (b.mem 20).toNat = j := by rw [rb 20 (by decide) (by decide),ra 20 (by decide),idx]
  obtain ⟨n4,h4,d,ed,id',od,d18,vd,fd⟩ := stamp_spec c hw (by rw [rc 0 (by decide) (by decide),b0])
    (by rw [rc 20 (by decide) (by decide),b20]) (x:=x) (by rw [rc 18 (by decide) (by decide),b18])
    (by rw [rc 19 (by decide) (by decide),b19]) (fit 7 (by decide) _ hp) (fit_idx fit (by omega))
  have d0 : (d.mem 0).toNat = k := by rw [fd 0 (by decide) (by omega),rc 0 (by decide) (by decide),b0]
  obtain ⟨n5,h5,t,et,it,ot,ft,vt⟩ := store_spec d hw d0 h0 (by decide) 18 (by decide)
  refine ⟨n1+(n2+(n3+(n4+n5))),?_,t,.seq ea (.seq eb (.seq ec (.seq ed et))),⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · exact Nat.add_le_add h1 (Nat.add_le_add h2 (Nat.add_le_add h3 (Nat.add_le_add h4 h5)))
  · exact it.trans (id'.trans (wc.1.trans (wb.1.trans ia)))
  · exact ot.trans (od.trans (wc.2.1.trans (wb.2.1.trans oa)))
  · intro i hi
    rw [ft _ (by omega) (by omega),fd _ (by omega) (by omega),rc _ (by omega) (by omega),
      rb _ (by omega) (by omega),ra _ (by omega)]
  · intro i hi ne6 ne61 ne7 ne0
    rw [ft _ (by omega) ne0,fd _ (by omega) ne7,wc.2.2.2 _ (by omega) ne61,
      wb.2.2.2 _ (by omega) ne6,ra _ (by omega)]
  · rw [ft _ (by omega) (by simp [addr_eq_iff]),fd _ (by omega) (by simp [addr_eq_iff]),
      wc.2.2.2 _ (by omega) (by simp [addr_eq_iff]),wb.2.2.1,a19]
  · rw [ft _ (by omega) (by simp [addr_eq_iff]),fd _ (by omega) (by simp [addr_eq_iff]),wc.2.2.1,b20]
  · rw [ft _ (by omega) (by simp [addr_eq_iff]),vd]
  · rw [vt,d18]
end DynApproxIdx.Main.SchedT34
namespace DynApproxIdx.Main.SchedT34
open DynBrooks NativeDyadicScheduler SchedLib MachineLemmas
open RangeTree.RAM (State Prim Block put)
variable {w k f j : ℕ}
set_option maxHeartbeats 1400000

private def stageB := Block.seq askB (.branch 7 freshB .skip)
private def stageC := askC + (2+freshC)

private def LogNext (s u : State w) (b : Key) (L : Locs) (j : ℕ) :=
  ((1,j) ∈ L ∧ (∀ i, 128 ≤ i → u.mem i = s.mem i)) ∨
  ((1,j) ∉ L ∧ (u.mem (addr (slot b) 6 (2*L.length))).toNat = 1 ∧
    (u.mem (addr (slot b) 6 (2*L.length+1))).toNat = j ∧
    (u.mem (addr (slot b) 7 (Nat.pair 1 j))).toNat = L.length+1 ∧
    (u.mem (addr (slot b) 0 7)).toNat = L.length+1)

private theorem stage_spec (s : State w) {b : Key} {L : Locs} {A : ℕ}
    (hw : 8 ≤ w) (key : (s.mem 0).toNat = slot b) (fit : addressFits w (slot b) A)
    (ha : 8 < A) (hp : Nat.pair 1 j < A) (hl : 2*(L.length+1)+1 < A)
    (log : payloadLog (host s) b L) (idx : (s.mem 20).toNat = j) :
    ∃ n ≤ stageC, ∃ u, SExec w (slot b) stageB s n u ∧ SlotFrame (slot b) s u L.length j ∧
      LogNext s u b L j := by
  obtain ⟨n,hn,a,e,ia,oa,fa,v19,test⟩ := ask_spec s hw key idx (fit 7 (by decide) _ hp)
  have touched : s.mem (addr (slot b) 7 (Nat.pair 1 j)) ≠ 0 ↔ (1,j) ∈ L := touched_iff log 1 j
  unfold stageC
  by_cases he : s.mem (addr (slot b) 7 (Nat.pair 1 j)) = 0
  · have len : (a.mem (addr (slot b) 0 7)).toNat = L.length := by
      rw [fa _ (.inr (le_trans (by decide : 20 ≤ 128) (addr_ge ..)))]
      exact log.1
    obtain ⟨m,hm,u,eu,⟨iu,ou,ru,fu⟩,vals⟩ :=
      fresh_spec a hw (by rw [fa 0 (by decide),key]) (by rw [fa 20 (by decide),idx]) v19 fit ha hp hl len
    refine ⟨n+(1+m),by omega,u,.seq e (.yes (by simp [test,he]) eu),
      ⟨iu.trans ia,ou.trans oa,fun i h => (ru i h).trans (fa i (by omega)),?_⟩,
      .inr ⟨fun h => touched.mpr h he,vals⟩⟩
    intro i hi a b c d
    exact (fu i hi a b c d).trans (fa i (by omega))
  · exact ⟨n+(1+0+1),by omega,a,.seq e (.no (test.trans (decide_eq_false he)) (.skip _)),
      ⟨ia,oa,fun i h => fa i (by omega),fun i hi _ _ _ _ => fa i (by omega)⟩,
      .inl ⟨touched.mp he,fun i hi => fa i (by omega)⟩⟩

end DynApproxIdx.Main.SchedT34
namespace DynApproxIdx.Main.SchedT34
open DynBrooks NativeDyadicScheduler SchedLib MachineLemmas
open RangeTree.RAM (State Prim Block put)
variable {w k f j : ℕ}
set_option maxHeartbeats 1400000
def logB := Block.seq stageB payloadB
def logC := stageC + (1+(indexC 1+1))

theorem log_spec (s : State w) {b : Key} {L : Locs} {j A : ℕ}
    (hw : 8 ≤ w) (key : (s.mem 0).toNat = slot b) (fit : addressFits w (slot b) A)
    (ha : 8 < A) (hj : j < A) (hp : Nat.pair 1 j < A) (hl : 2*(L.length+1)+1 < A)
    (log : payloadLog (host s) b L) (idx : (s.mem 20).toNat = j) :
    ∃ n ≤ logC, ∃ t, SExec w (slot b) logB s n t ∧
      (∃ M, payloadLog (host t) b M ∧ M.take L.length = L ∧ M.length ≤ L.length+1) ∧
      t.input=s.input ∧ t.output=s.output ∧ (∀ i, i < 4 ∨ 22 ≤ i ∧ i < 128 → t.mem i=s.mem i) ∧
      (∀ f i, (f ≠ 1 ∨ i ≠ j) → f ≠ 6 → f ≠ 7 → (f ≠ 0 ∨ i ≠ 7) →
        t.mem (addr (slot b) f i) = s.mem (addr (slot b) f i)) ∧
      t.mem (addr (slot b) 1 j) = s.mem 21 := by
  obtain ⟨n,hn,u,eu,⟨iu,ou,ru,fu⟩,next⟩ := stage_spec s hw key fit ha hp hl log idx
  have uk : (u.mem 0).toNat = slot b := by rw [ru 0 (by decide),key]
  have uj : (u.mem 20).toNat = j := by rw [ru 20 (by decide),idx]
  obtain ⟨m,hm,t,et,⟨it,ot,vt,ft⟩⟩ := payload_spec u hw uk uj (fit 1 (by decide) j hj)
  have write (f i : ℕ) (ne : f ≠ 1 ∨ i ≠ j) :
      t.mem (addr (slot b) f i) = u.mem (addr (slot b) f i) :=
    ft _ (.inr (le_trans (by decide : 18 ≤ 128) (addr_ge ..))) (by intro e;rw [addr_eq_iff] at e;omega)
  refine ⟨n+m,Nat.add_le_add hn hm,t,.seq eu et,?_,it.trans iu,ot.trans ou,?_,?_,
    vt.trans (ru 21 (by decide))⟩
  · rcases next with ⟨old,frame⟩ | ⟨fresh,h6,h61,h7,h0⟩
    · refine ⟨L,touched_write log j old ?_ ?_,by simp,by omega⟩
      · change (t.mem _).toNat = _
        rw [write 0 7 (.inl (by decide)),frame _ (addr_ge ..)]
        exact log.1
      · intro a i _ ne
        exact (write a i ne).trans (frame _ (addr_ge ..))
    · refine ⟨L ++ [(1,j)],payloadLog_append log fresh (by decide) (by decide) ?_ ?_ ?_ ?_ ?_,by simp,by simp⟩
      · change (t.mem _).toNat = _
        rw [write 6 _ (.inl (by decide)),h6]
      · change (t.mem _).toNat = _
        rw [write 6 _ (.inl (by decide)),h61]
      · change (t.mem _).toNat = _
        rw [write 7 _ (.inl (by decide)),h7]
      · change (t.mem _).toNat = _
        rw [write 0 _ (.inl (by decide)),h0]
      · rintro a ⟨d,i,_,rfl⟩ ne1 ne2 ne3 ne4 ne5
        exact (ft _ (.inr (le_trans (by decide : 18 ≤ 128) (addr_ge ..))) ne5).trans
          (fu _ (addr_ge ..) ne1 ne2 ne3 ne4)
  · intro i hi
    have := addr_ge (slot b) 1 j
    exact (ft i (by omega) (by omega)).trans (ru i (by omega))
  · intro f i ne n6 n7 n0
    refine (write f i ne).trans (fu _ (addr_ge ..) ?_ ?_ ?_ ?_)
    all_goals intro e;rw [addr_eq_iff] at e;omega
end DynApproxIdx.Main.SchedT34
namespace DynApproxIdx.Main.SchedT34
open DynBrooks NativeDyadicScheduler SchedLib MachineLemmas
open DelayedDyadicCover (Block)
variable {w k : ℕ}

def EraseBody (Pv : Program) (body : RangeTree.RAM.Block) (K : ℕ) : Prop :=
  ∀ {w : ℕ} (b : Block) (input : List ℕ) (locations : List (ℕ × ℕ)) (virtual : Config w)
    (s : RangeTree.RAM.State w) (virtualLimit addressBound : ℕ),
    8 ≤ w → addressFits w (slot b) addressBound → 8 < addressBound →
    (∀ j < virtualLimit, j < addressBound ∧ Nat.pair 1 j < addressBound) →
    2 * (locations.length + 1) + 1 < addressBound →
    checkpoint (⟨0, s.mem, [], 0, [], ∅⟩ : Config w) b input virtual →
    payloadLog (⟨0, s.mem, [], 0, [], ∅⟩ : Config w) b locations →
    (s.mem 0).toNat = slot b → inputFits w input → input.length < addressBound →
    Pv.length + 1 < 2^w →
    AccessFits Pv virtualLimit virtual → (∀ i ≥ virtualLimit, virtual.mem i = 0) →
    ∃ m ≤ K, ∃ t, SExec w (slot b) body s m t ∧
      checkpoint (⟨0, t.mem, [], 0, [], ∅⟩ : Config w) b input
        (DynBrooks.step Pv (fun _ => 0) virtual) ∧
      (∃ locations', payloadLog (⟨0, t.mem, [], 0, [], ∅⟩ : Config w) b locations' ∧
        locations'.take locations.length = locations ∧ locations'.length ≤ locations.length + 1) ∧
      t.input = s.input ∧ t.output = s.output ∧
      (∀ i, i < 4 ∨ 22 ≤ i ∧ i < 128 → t.mem i = s.mem i) ∧
      (∀ i ≥ 4, i ≠ 7 → t.mem (addr (slot b) 0 i) = s.mem (addr (slot b) 0 i)) ∧
      (∀ f i, f ≠ 1 → f ≠ 6 → f ≠ 7 → f ≠ 0 → t.mem (addr (slot b) f i) = s.mem (addr (slot b) f i))

theorem erase_body_exists : ∃ body K, EraseBody RangeTree.RAM.eraseProgram body K := by
  obtain ⟨emit,K,h⟩ := all_block_cases (logB:=logB) (logC:=logC) (@log_spec) RangeTree.RAM.eraseCmd.emit
  exact ⟨_,_,step_of_cases h⟩
end DynApproxIdx.Main.SchedT34

namespace DynApproxIdx.Main.SchedT34
open DynBrooks NativeDyadicScheduler SchedLib MachineLemmas
open DelayedDyadicCover (Block)
variable {w k : ℕ}


open RangeTree.RAM (State Prim)
set_option maxHeartbeats 1200000

def testEnd (p : ℕ) := RangeTree.RAM.Block.seq (getB 0 1 18) (.seq (litB 19 p)
  (pb [.sub 4 18 19,.div 4 4 4,.sub 5 5 5,.sub 4 5 4]))
def testCost (p : ℕ) := (locC 0 1 + 1) + (litC 19 p + 4)

theorem positive_if_diff (hw : 8 ≤ w) (x y : BitVec w) :
    (-(BitVec.udiv (x-y) (x-y))).msb = decide (x.toNat ≠ y.toNat) := by
  have big : 128 ≤ 2^(w-1) := Nat.pow_le_pow_right (show 2 > 0 by decide) (show 7 ≤ w-1 by omega)
  have h : (BitVec.udiv (x-y) (x-y)).toNat = if x.toNat = y.toNat then 0 else 1 := by
    rw [toNat_udiv]
    split
    · rename_i eq;rw [BitVec.eq_of_toNat_eq eq];simp
    · rename_i ne
      exact Nat.div_self (Nat.pos_of_ne_zero (fun h => ne (by
        have he : x-y = 0 := BitVec.eq_of_toNat_eq h
        have e : x = y := by simpa [he] using (BitVec.sub_add_cancel x y).symm
        rw [e])))
  rw [neg_test hw _ (by rw [h]; split <;> omega),h]
  split <;> simp_all

private theorem testEnd_spec (s : State w) (hw : 8 ≤ w) (key : (s.mem 0).toNat = k)
    (fit : addr k 0 1 < 2^w) (p : ℕ) (lim : p < 2^w) :
    ∃ n ≤ testCost p, ∃ t, SExec w k (testEnd p) s n t ∧
      (∀ i, i < 4 ∨ 22 ≤ i → t.mem i = s.mem i) ∧
      (t.mem 4).msb = decide ((s.mem (addr k 0 1)).toNat ≠ p) := by
  obtain ⟨m,hm,u,eu,_,_,fu,vu⟩ := get_spec s hw key fit 18 (by decide) (by decide)
  obtain ⟨v,ev,v19,fv,_⟩ := lit_spec (k:=k) u hw 19 p (by decide) lim
  have ez := sexec_pb k [.sub 4 18 19,.div 4 4 4,.sub 5 5 5,.sub 4 5 4] v
    ⟨by simp [PrimSafe],by simp [PrimSafe],by simp [PrimSafe],by simp [PrimSafe],trivial⟩
  refine ⟨m+(litC 19 p+4),Nat.add_le_add hm le_rfl,_,.seq eu (.seq ev ez),?_,?_⟩
  · intro i hi
    simp [PRun,stP,Prim.instr,memStep,Function.update_apply,show i ≠ 4 by omega,show i ≠ 5 by omega,
      fv i (by omega) (by omega),fu i (by omega) (by omega)]
  · simp only [PRun,stP,Prim.instr,memStep,Function.update_apply,if_true,
      if_neg (show (4:ℕ) ≠ 5 by decide),if_neg (show (5:ℕ) ≠ 4 by decide),BitVec.sub_self,BitVec.zero_sub]
    rw [positive_if_diff hw, v19,fv 18 (by decide) (by decide),vu]
end DynApproxIdx.Main.SchedT34
namespace DynApproxIdx.Main.SchedT34
open DynBrooks NativeDyadicScheduler SchedLib MachineLemmas
open RangeTree.RAM (State Prim Block put)
variable {w k K : ℕ}
set_option maxHeartbeats 1800000

def EFrame (s t : State w) (b : Key) :=
  (∀ i, i < 4 ∨ 22 ≤ i ∧ i < 128 → t.mem i = s.mem i) ∧
  (∀ i ≥ 4, i ≠ 7 → t.mem (addr (slot b) 0 i) = s.mem (addr (slot b) 0 i)) ∧
  ∀ f i, f ≠ 1 → f ≠ 6 → f ≠ 7 → f ≠ 0 → t.mem (addr (slot b) f i) = s.mem (addr (slot b) f i)

private theorem EFrame.trans {s t u : State w} {b : Key}
    (l : EFrame s t b) (r : EFrame t u b) : EFrame s u b :=
  ⟨fun i hi => (r.1 i hi).trans (l.1 i hi),
   fun i h n => (r.2.1 i h n).trans (l.2.1 i h n),
   fun f i a c d e => (r.2.2 f i a c d e).trans (l.2.2 f i a c d e)⟩

private theorem EFrame.pass {s t : State w} {b : Key}
    (h : ∀ i, i < 4 ∨ 22 ≤ i → t.mem i = s.mem i) : EFrame s t b :=
  ⟨fun i hi => h i (by omega),fun i _ _ => h _ (.inr (le_trans (by decide : 22 ≤ 128) (addr_ge ..))),
    fun f i _ _ _ _ => h _ (.inr (le_trans (by decide : 22 ≤ 128) (addr_ge ..)))⟩

def EPost (s t : State w) (b : Key) (xs : List ℕ) (L : Locs) (v : Config w) (m : ℕ) :=
  EFrame s t b ∧ checkpoint (host t) b xs v ∧
    ∃ M, payloadLog (host t) b M ∧ M.take L.length = L ∧ M.length ≤ L.length+m

def endLoop (body : Block) (p : ℕ) := Block.loop 4 (.seq body (testEnd p))

private theorem at_end (P : Program) (v : Config w) (eq : v.pc = P.length) (m : ℕ) :
    run P (fun _ => 0) v m = v := by
  have h : step P (fun _ => 0) v = v := by simp [step,eq]
  induction m with
  | zero => rfl
  | succ n ih => rw [run_succ,h,ih]

private theorem end_loop_exec {P : Program} {body : Block} (tick : EraseBody P body K)
    {b : Key} {A V : ℕ} {xs : List ℕ} (hw : 8 ≤ w) (fit : addressFits w (slot b) A)
    (ha : 8 < A) (vl : ∀ j < V, j < A ∧ Nat.pair 1 j < A)
    (inp : inputFits w xs) (ilen : xs.length < A) (lim : P.length+1 < 2^w)
    (m : ℕ) (s : State w) (v : Config w) (L : Locs)
    (key : (s.mem 0).toNat = slot b) (space : 2*(L.length+m)+1 < A)
    (cp : checkpoint (host s) b xs v) (log : payloadLog (host s) b L)
    (test : (s.mem 4).msb = decide (v.pc ≠ P.length))
    (last : (run P (fun _ => 0) v m).pc = P.length)
    (safe : ∀ i ≤ m, let u := run P (fun _ => 0) v i
                     AccessFits P V u ∧ ∀ j ≥ V, u.mem j = 0) :
    ∃ n ≤ m*(K+testCost P.length+2)+2, ∃ t,
      SExec w (slot b) (endLoop body P.length) s n t ∧
      EPost s t b xs L (run P (fun _ => 0) v m) m ∧ 0 < n := by
  induction m generalizing s v L with
  | zero =>
    change v.pc = P.length at last
    refine ⟨2,by omega,s,.stop (by simp [test,last]),⟨EFrame.pass (by intros; rfl),cp,L,log,?_,?_⟩,by decide⟩ <;> simp
  | succ m ih =>
    by_cases done : v.pc = P.length
    · rw [at_end P v done]
      exact ⟨2,by omega,s,.stop (by simp [test,done]),⟨EFrame.pass (by intros; rfl),cp,L,log,by simp,by omega⟩,by decide⟩
    have h := safe 0 (by omega)
    obtain ⟨a,ha',u,eu,cu,⟨M,mu,pr,le⟩,_,_,reg,hdr,rest⟩ :=
      tick b xs L v s V A hw fit ha vl (by omega) cp log key inp ilen lim h.1 h.2
    have ku : (u.mem 0).toNat = slot b := by rw [reg 0 (by decide),key]
    obtain ⟨c,hc,t,et,ft,tt⟩ := testEnd_spec u hw ku (fit 0 (by decide) 1 (by omega)) P.length (by omega)
    have same (f i : ℕ) : (host t).mem (addr (slot b) f i) = (host u).mem (addr (slot b) f i) :=
      ft _ (.inr (le_trans (by decide : 22 ≤ 128) (addr_ge ..)))
    have ct := cp_change same cu
    have mt := pl_change same mu
    have pc : (u.mem (addr (slot b) 0 1)).toNat = (step P (fun _ => 0) v).pc := cu.2.2.2.2.2.1
    rw [pc] at tt
    rw [run_succ] at last ⊢
    obtain ⟨d,hd,z,ez,⟨fz,cz,N,nz,pr',le'⟩,_⟩ :=
      ih t _ M (by rw [ft 0 (by decide),ku]) (by omega) ct mt tt last
        (by intro i hi; have hh := safe (i+1) (by omega);rw [run_succ] at hh;exact hh)
    refine ⟨1+(a+c)+1+d,?_,z,.more (by simp [test,done]) (.seq eu et) ez,
      ⟨EFrame.trans ⟨reg,hdr,rest⟩ ((EFrame.pass ft).trans fz),cz,N,nz,log_trans pr pr',by omega⟩,by omega⟩
    rw [Nat.succ_mul];omega
end DynApproxIdx.Main.SchedT34
namespace DynApproxIdx.Main.SchedT34
open DynBrooks NativeDyadicScheduler SchedLib MachineLemmas
open RangeTree.RAM (State Prim Block put)
variable {w k : ℕ}
set_option maxHeartbeats 2500000

def HFrame (s t : State w) (k : ℕ) :=
  ∀ i, i < 4 ∨ 128 ≤ i → i ≠ addr k 0 1 → i ≠ addr k 0 2 → i ≠ addr k 0 3 → t.mem i=s.mem i

def pushH := Block.seq (getB 0 1 22) (.seq (getB 0 2 23) (.seq (getB 0 3 24)
    (.seq (pb [.one 18,.sub 19 19 19]) (.seq (putB 0 1 18) (.seq (putB 0 2 19) (putB 0 3 19))))))
def popH := Block.seq (putB 0 1 22) (.seq (putB 0 2 23) (putB 0 3 24))
def popC := (locC 0 1+1)+((locC 0 2+1)+(locC 0 3+1))
def pushC := (locC 0 1+1)+((locC 0 2+1)+((locC 0 3+1)+(2+popC)))

private theorem put3_spec {A : ℕ} (s : State w) (hw : 8 ≤ w)
    (key : (s.mem 0).toNat = k) (fit : addressFits w k A) (ha : 8 < A)
    (a b c : ℕ) (al : 18 ≤ a) (au : a < 128) (bl : 18 ≤ b) (bu : b < 128) (cl : 18 ≤ c) (cu : c < 128) :
    ∃ n ≤ popC, ∃ t, SExec w k (.seq (putB 0 1 a) (.seq (putB 0 2 b) (putB 0 3 c))) s n t ∧
      (∀ i, i < 4 ∨ 18 ≤ i → i ≠ addr k 0 1 → i ≠ addr k 0 2 → i ≠ addr k 0 3 → t.mem i = s.mem i) ∧
      t.mem (addr k 0 1) = s.mem a ∧ t.mem (addr k 0 2) = s.mem b ∧ t.mem (addr k 0 3) = s.mem c := by
  have h1 := addr_ge k 0 1
  have h2 := addr_ge k 0 2
  have h3 := addr_ge k 0 3
  obtain ⟨n,hn,u,eu,_,_,fu,vu⟩ := store_spec s hw key (fit 0 (by decide) 1 (by omega)) (by decide) a al
  have uk : (u.mem 0).toNat = k := by rw [fu _ (by decide) (by omega),key]
  obtain ⟨m,hm,v,ev,_,_,fv,vv⟩ := store_spec u hw uk (fit 0 (by decide) 2 (by omega)) (by decide) b bl
  have vk : (v.mem 0).toNat = k := by rw [fv _ (by decide) (by omega),uk]
  obtain ⟨p,hp,t,et,_,_,ft,vt⟩ := store_spec v hw vk (fit 0 (by decide) 3 (by omega)) (by decide) c cl
  refine ⟨n+(m+p),Nat.add_le_add hn (Nat.add_le_add hm hp),t,.seq eu (.seq ev et),?_,?_,?_,?_⟩
  · intro i hi a b c;rw [ft i hi c,fv i hi b,fu i hi a]
  · rw [ft _ (by omega) (by simp [addr_eq_iff]),fv _ (by omega) (by simp [addr_eq_iff]),vu]
  · rw [ft _ (by omega) (by simp [addr_eq_iff]),vv,fu b (by omega) (by omega)]
  · rw [vt,fv c (by omega) (by omega),fu c (by omega) (by omega)]

private theorem push_spec {A : ℕ} (s : State w) (hw : 8 ≤ w)
    (key : (s.mem 0).toNat = k) (fit : addressFits w k A) (ha : 8 < A) :
    ∃ n ≤ pushC, ∃ t, SExec w k pushH s n t ∧ HFrame s t k ∧
      t.mem 22 = s.mem (addr k 0 1) ∧ t.mem 23 = s.mem (addr k 0 2) ∧ t.mem 24 = s.mem (addr k 0 3) ∧
      (t.mem (addr k 0 1)).toNat = 1 ∧ (t.mem (addr k 0 2)).toNat = 0 ∧ (t.mem (addr k 0 3)).toNat = 0 := by
  have h1 := addr_ge k 0 1
  have h2 := addr_ge k 0 2
  have h3 := addr_ge k 0 3
  obtain ⟨n,hn,u,eu,_,_,fu,vu⟩ := get_spec s hw key (fit 0 (by decide) 1 (by omega)) 22 (by decide) (by decide)
  have uk : (u.mem 0).toNat = k := by rw [fu _ (by decide) (by decide),key]
  obtain ⟨m,hm,v,ev,_,_,fv,vv⟩ := get_spec u hw uk (fit 0 (by decide) 2 (by omega)) 23 (by decide) (by decide)
  have vk : (v.mem 0).toNat = k := by rw [fv _ (by decide) (by decide),uk]
  obtain ⟨p,hp,z,ez,_,_,fz,vz⟩ := get_spec v hw vk (fit 0 (by decide) 3 (by omega)) 24 (by decide) (by decide)
  let a := PRun [.one 18,.sub 19 19 19] z
  have ea := sexec_pb k [.one 18,.sub 19 19 19] z ⟨by simp [PrimSafe],by simp [PrimSafe],trivial⟩
  have fa (i : ℕ) (hi : i < 4 ∨ 22 ≤ i) : a.mem i = z.mem i := by
    simp [a,PRun,stP,Prim.instr,memStep,Function.update_apply,show i ≠ 18 by omega,show i ≠ 19 by omega]
  have ak : (a.mem 0).toNat = k := by rw [fa _ (by decide),fz _ (by decide) (by decide),vk]
  obtain ⟨q,hq,t,et,ft,v1,v2,v3⟩ := put3_spec a hw ak fit ha 18 19 19
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨n+(m+(p+(2+q))),Nat.add_le_add hn (Nat.add_le_add hm (Nat.add_le_add hp (Nat.add_le_add le_rfl hq))),t,
    .seq eu (.seq ev (.seq ez (.seq ea et))),?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi a b c
    rw [ft i (by omega) a b c,fa i (by omega),fz i (by omega) (by omega),fv i (by omega) (by omega),fu i (by omega) (by omega)]
  · rw [ft 22 (by decide) (by omega) (by omega) (by omega),fa 22 (by decide),fz 22 (by decide) (by decide),
      fv 22 (by decide) (by decide),vu]
  · rw [ft 23 (by decide) (by omega) (by omega) (by omega),fa 23 (by decide),fz 23 (by decide) (by decide),vv,
      fu _ (by omega) (by omega)]
  · rw [ft 24 (by decide) (by omega) (by omega) (by omega),fa 24 (by decide),vz,
      fv _ (by omega) (by omega),fu _ (by omega) (by omega)]
  · rw [v1];simp [a,PRun,stP,Prim.instr,memStep,show 0 < w by omega]
  · rw [v2];simp [a,PRun,stP,Prim.instr,memStep]
  · rw [v3];simp [a,PRun,stP,Prim.instr,memStep]
end DynApproxIdx.Main.SchedT34
namespace DynApproxIdx.Main.SchedT34
open DynBrooks NativeDyadicScheduler SchedLib MachineLemmas
open RangeTree.RAM (State Prim Block put)
def EntryLog (logB : Block) (logC : ℕ) :=
  ∀ {w : ℕ} (s : State w) {b : Key} {L : Locs} {j A : ℕ}, 8 ≤ w →
    (s.mem 0).toNat = slot b → addressFits w (slot b) A → 8 < A → j < A → Nat.pair 1 j < A →
    2*(L.length+1)+1 < A → payloadLog (host s) b L → (s.mem 20).toNat = j →
    ∃ n ≤ logC, ∃ t, SExec w (slot b) logB s n t ∧
    (∃ M, payloadLog (host t) b M ∧ M.take L.length = L ∧ M.length ≤ L.length+1) ∧
    t.input=s.input ∧ t.output=s.output ∧ (∀ i < 4, t.mem i=s.mem i) ∧
    (∀ f i, (f ≠ 1 ∨ i ≠ j) → f ≠ 6 → f ≠ 7 → (f ≠ 0 ∨ i ≠ 7) →
      t.mem (addr (slot b) f i) = s.mem (addr (slot b) f i)) ∧
    t.mem (addr (slot b) 1 j) = s.mem 21
variable {w k K logC : ℕ} {s t : State w} {b : Key} {logB : Block}
set_option maxHeartbeats 2000000

private theorem HFrame.sameCell (h : HFrame s t k) (f i : ℕ) (ok : f ≠ 0 ∨ i = 0 ∨ 4 ≤ i) :
    t.mem (addr k f i) = s.mem (addr k f i) := by
  apply h _ (.inr (addr_ge ..))
  all_goals intro e;rw [addr_eq_iff] at e;omega

private theorem HFrame.reg (h : HFrame s t k) (i : ℕ) (hi : i < 4) : t.mem i = s.mem i := by
  have h1 := addr_ge k 0 1
  have h2 := addr_ge k 0 2
  have h3 := addr_ge k 0 3
  exact h _ (.inl hi) (by omega) (by omega) (by omega)

private theorem HFrame.log {L : Locs} (h : HFrame s t (slot b)) (pl : payloadLog (host s) b L) :
    payloadLog (host t) b L := by
  obtain ⟨len,nd,read,cover,tailzero,mark⟩ := pl
  have h0 := h.sameCell 0 7 (by decide)
  have h6 (i : ℕ) := h.sameCell 6 i (.inl (by decide))
  have h7 (i : ℕ) := h.sameCell 7 i (.inl (by decide))
  refine ⟨?_,nd,?_,?_,?_,?_⟩
  · simpa only [host,word,h0] using len
  · intro i f j hi
    simpa only [host,word,h6,h7] using read i f j hi
  · intro f i lo up ne
    exact cover f i lo up (by simpa only [host,h.sameCell f i (.inl (by omega))] using ne)
  · intro i hi;simpa only [host,h6] using tailzero i hi
  · intro i hi;exact mark i (by simpa only [host,h7] using hi)

def eraseSeed (s : State w) (b : Key) (i : ℕ) : Config w :=
  ⟨0,data (host s) (slot b),[i],0,[],∅⟩

def afterRead (s : State w) (b : Key) (i : ℕ) : Config w :=
  ⟨1,Function.update (data (host s) (slot b)) 50 (BitVec.ofNat w i),[],0,[],{50}⟩

private theorem firstRead (s : State w) (b : Key) (i : ℕ) :
    step RangeTree.RAM.eraseProgram (fun _ => 0) (eraseSeed s b i) = afterRead s b i := by
  have fetch : RangeTree.RAM.eraseProgram[0]? = some (.read 50) := rfl
  unfold step
  simp [eraseSeed,fetch,Config.assign,afterRead]

def firstB (logger : Block) := Block.seq (litB 19 50) (.seq (.prim (.copy 20 19)) (.seq logger pushH))
def firstC (C : ℕ) := litC 19 50+(1+(C+pushC))

private theorem first_spec (lg : EntryLog logB logC) {A i : ℕ} {L : Locs}
    (hw : 8 ≤ w) (key : (s.mem 0).toNat = slot b) (fit : addressFits w (slot b) A)
    (ha : 8 < A) (hj : 50 < A) (hp : Nat.pair 1 50 < A) (hl : 2*(L.length+1)+1 < A)
    (log : payloadLog (host s) b L) (own : owner (host s) b) (idx : (s.mem 21).toNat = i) :
    ∃ n ≤ firstC logC, ∃ t, SExec w (slot b) (firstB logB) s n t ∧
      checkpoint (host t) b [] (afterRead s b i) ∧
      (∃ M, payloadLog (host t) b M ∧ M.take L.length = L ∧ M.length ≤ L.length+1) ∧
      (∀ r < 4, t.mem r = s.mem r) ∧
      (∀ r ≥ 4, r ≠ 7 → t.mem (addr (slot b) 0 r) = s.mem (addr (slot b) 0 r)) ∧
      (∀ f j, 2 ≤ f → f ≤ 5 → t.mem (addr (slot b) f j) = s.mem (addr (slot b) f j)) ∧
      t.mem 22 = s.mem (addr (slot b) 0 1) ∧ t.mem 23 = s.mem (addr (slot b) 0 2) ∧
      t.mem 24 = s.mem (addr (slot b) 0 3) := by
  have big : 256 ≤ 2^w := Nat.pow_le_pow_right (show 2 > 0 by decide) hw
  obtain ⟨a,ea,a19,fa,_⟩ := lit_spec (k:=slot b) s hw 19 50 (by decide) (by omega)
  let u := put a 20 (a.mem 19)
  have eu : SExec w (slot b) (.prim (.copy 20 19)) a 1 u := .prim (by simp [PrimSafe]) rfl
  have gu (r : ℕ) (hi : r < 4 ∨ 21 ≤ r) : u.mem r = s.mem r := by
    simp [u,put,show r ≠ 20 by omega,fa r (by omega) (by omega)]
  have slotU (f j : ℕ) : (host u).mem (addr (slot b) f j) = (host s).mem (addr (slot b) f j) :=
    gu _ (.inr (le_trans (by decide : 21 ≤ 128) (addr_ge ..)))
  have ku : (u.mem 0).toNat = slot b := by rw [gu 0 (by decide),key]
  have u20 : (u.mem 20).toNat = 50 := by simp [u,put,a19]
  obtain ⟨n,hn,v,ev,⟨M,pl,pr,le⟩,_,_,rv,fv,hit⟩ :=
    lg u hw ku fit ha hj hp hl (pl_change slotU log) u20
  have kv : (v.mem 0).toNat = slot b := by rw [rv 0 (by decide),ku]
  obtain ⟨m,hm,z,ez,hz,z22,z23,z24,pc,y,x⟩ := push_spec v hw kv fit ha
  have hdr (j : ℕ) (ne : j ≠ 7) : v.mem (addr (slot b) 0 j) = s.mem (addr (slot b) 0 j) :=
    (fv 0 j (.inl (by decide)) (by decide) (by decide) (.inr ne)).trans (slotU 0 j)
  refine ⟨litC 19 50+(1+(n+m)),Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add hn hm)),z,
    .seq ea (.seq eu (.seq ev ez)),?_,⟨M,hz.log pl,pr,le⟩,?_,?_,?_,z22.trans (hdr _ (by decide)),
    z23.trans (hdr _ (by decide)),z24.trans (hdr _ (by decide))⟩
  · refine ⟨?_,by simp [wordsAt],x,y,by simp [snapshot,afterRead],pc,?_⟩
    · change (z.mem _).toNat = _
      rw [hz.sameCell 0 0 (by decide),hdr 0 (by decide)]
      exact own
    · funext j
      change z.mem (addr (slot b) 1 j) = Function.update (data (host s) (slot b)) 50 (BitVec.ofNat w i) j
      rw [hz.sameCell _ _ (.inl (by decide))]
      by_cases eq : j=50
      · subst j;rw [Function.update_self,hit,gu 21 (by decide),←idx,BitVec.ofNat_toNat];simp
      · rw [Function.update_of_ne eq]
        exact (fv 1 j (.inr eq) (by decide) (by decide) (.inl (by decide))).trans (slotU 1 j)
  · intro r hr;rw [hz.reg r hr,rv r hr,gu r (.inl hr)]
  · intro r hr ne; exact (hz.sameCell 0 r (.inr (.inr hr))).trans (hdr r ne)
  · intro f j lo up
    exact (hz.sameCell f j (.inl (by omega))).trans
      ((fv f j (.inl (by omega)) (by omega) (by omega) (.inl (by omega))).trans (slotU f j))
end DynApproxIdx.Main.SchedT34
namespace DynApproxIdx.Main.SchedT34
open DynBrooks NativeDyadicScheduler SchedLib MachineLemmas
open RangeTree.RAM (State Prim Block put)
open PairedStaticRectangles (Point)
variable {w K logC : ℕ} {s t : State w} {b : Key} {body logB : Block}
set_option maxHeartbeats 3000000

def ep := RangeTree.RAM.eraseProgram
def untilEnd (body : Block) := Block.seq (testEnd ep.length) (endLoop body ep.length)
private theorem until_spec (tick : EraseBody ep body K)
    {A V : ℕ} {v : Config w} {L : Locs} {m : ℕ} (hw : 8 ≤ w) (fit : addressFits w (slot b) A)
    (ha : 8 < A) (vl : ∀ j < V, j < A ∧ Nat.pair 1 j < A) (lim : ep.length+1 < 2^w)
    (key : (s.mem 0).toNat = slot b) (space : 2*(L.length+m)+1 < A)
    (cp : checkpoint (host s) b [] v) (log : payloadLog (host s) b L)
    (last : (run ep (fun _ => 0) v m).pc = ep.length)
    (safe : ∀ i ≤ m, let u := run ep (fun _ => 0) v i
                     AccessFits ep V u ∧ ∀ j ≥ V, u.mem j = 0) :
    ∃ n ≤ testCost ep.length+(m*(K+testCost ep.length+2)+2), ∃ t,
      SExec w (slot b) (untilEnd body) s n t ∧
      EPost s t b [] L (run ep (fun _ => 0) v m) m ∧ 0 < n := by
  obtain ⟨a,ha',u,eu,fu,test⟩ := testEnd_spec s hw key (fit 0 (by decide) 1 (by omega)) ep.length (by omega)
  have same (f i : ℕ) : (host u).mem (addr (slot b) f i) = (host s).mem (addr (slot b) f i) :=
    fu _ (.inr (le_trans (by decide : 22 ≤ 128) (addr_ge ..)))
  have pc : (s.mem (addr (slot b) 0 1)).toNat = v.pc := cp.2.2.2.2.2.1
  rw [pc] at test
  obtain ⟨n,hn,t,e,⟨f,c,p⟩,pos⟩ := end_loop_exec tick hw fit ha vl (by simp [inputFits])
    (by simp;omega) lim m u v L (by rw [fu 0 (by decide),key]) space (cp_change same cp)
    (pl_change same log) test last safe
  exact ⟨a+n,Nat.add_le_add ha' hn,t,.seq eu e,⟨(EFrame.pass fu).trans f,c,p⟩,by omega⟩

def erasePoint (logger body : Block) := Block.seq (firstB logger) (.seq (untilEnd body) popH)
def pointC (logC K : ℕ) := firstC logC + 2*testCost ep.length + K + 4 + popC

def PointDone (b : Key) (pts : List Point) (S : Set ℕ) (V fuel : ℕ) (L : Locs) (s t : State w) :=
  owner (host t) b ∧ rangeState (host t) b pts S ∧ (∀ j ≥ V, data (host t) (slot b) j = 0) ∧
  (∃ M, payloadLog (host t) b M ∧ M.take L.length = L ∧ M.length ≤ L.length+fuel) ∧
  (∀ r < 4, t.mem r = s.mem r) ∧
  (∀ r, r ≠ 7 → t.mem (addr (slot b) 0 r) = s.mem (addr (slot b) 0 r)) ∧
  ∀ f j, 2 ≤ f → f ≤ 5 → t.mem (addr (slot b) f j) = s.mem (addr (slot b) f j)

theorem erase_point_spec (tick : EraseBody ep body K) (lg : EntryLog logB logC)
    {A V fuel i : ℕ} {L : Locs} {pts : List Point} {S : Set ℕ}
    (hw : 8 ≤ w) (fit : addressFits w (slot b) A)
    (ha : 8 < A) (vl : ∀ j < V, j < A ∧ Nat.pair 1 j < A) (lim : ep.length+1 < 2^w)
    (key : (s.mem 0).toNat = slot b) (space : 2*(L.length+fuel)+1 < A)
    (own : owner (host s) b) (log : payloadLog (host s) b L)
    (range : rangeState (host s) b pts S) (zero : ∀ j ≥ V, data (host s) (slot b) j = 0)
    (sub : S ⊆ {j | j < pts.length}) (mem : i ∈ S) (idx : (s.mem 21).toNat = i)
    (kernel : EraseKernel w fuel V pts) :
    ∃ n ≤ pointC logC K * (fuel+1), ∃ t, SExec w (slot b) (erasePoint logB body) s n t ∧
      PointDone b pts ((RROp.del i).apply S) V fuel L s t ∧ 0 < n := by
  obtain ⟨cost,hc,last,empty,repr,safe⟩ :=
    kernel (eraseSeed s b i) S i sub mem range zero
  change (run ep (fun _ => 0) (eraseSeed s b i) cost).input = [] at empty
  cases cost with
  | zero => change [i] = [] at empty;contradiction
  | succ m =>
    have read := firstRead s b i
    have fit50 : 50 < V := (safe 0 (by omega)).1 (.read 50) rfl 50 (by simp [accessed])
    obtain ⟨jA,pA⟩ := vl _ fit50
    obtain ⟨n,hn,u,eu,cu,⟨M,mu,pr,le⟩,ru,hu,other,a1,a2,a3⟩ :=
      first_spec lg hw key fit ha jA pA (by omega) log own idx
    let z := run ep (fun _ => 0) (afterRead s b i) m
    have eq : run ep (fun _ => 0) (eraseSeed s b i) (m+1) = z := by
      rw [run_succ];exact congrArg (fun c => run ep (fun _ => 0) c m) read
    change (run ep (fun _ => 0) (eraseSeed s b i) (m+1)).pc = ep.length at last
    change RangeTree.Represents (run ep (fun _ => 0) (eraseSeed s b i) (m+1)) pts _ at repr
    rw [eq] at last repr
    have sz (r : ℕ) (hr : r ≤ m) :
        let v := run ep (fun _ => 0) (afterRead s b i) r
        AccessFits ep V v ∧ ∀ j ≥ V, v.mem j = 0 := by
      have h := safe (r+1) (by omega)
      change let v := run ep (fun _ => 0) (eraseSeed s b i) (r+1)
             AccessFits ep V v ∧ ∀ j ≥ V, v.mem j = 0 at h
      rw [run_succ] at h;unfold ep at *;rw [read] at h;exact h
    have ku : (u.mem 0).toNat = slot b := by rw [ru 0 (by decide),key]
    obtain ⟨p,hp,v,ev,⟨fv,cv,N,ln,pr',le'⟩,pos⟩ :=
      until_spec tick (m:=m) hw fit ha vl lim ku (by omega) cu mu last sz
    have kv : (v.mem 0).toNat = slot b := by rw [fv.1 0 (by decide),ku]
    obtain ⟨q,hq,t,et,ft,t1,t2,t3⟩ := put3_spec v hw kv fit ha 22 23 24
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have ht : HFrame v t (slot b) := fun i hi => ft i (by omega)
    have dat : data (host t) (slot b) = z.mem :=
      (show data (host t) (slot b) = data (host v) (slot b) from
        funext (fun j => ht.sameCell 1 j (.inl (by decide)))).trans cv.2.2.2.2.2.2
    refine ⟨n+(p+q),?_,t,.seq eu (.seq ev et),⟨?_,?_,?_,⟨N,ht.log ln,log_trans pr pr',by omega⟩,?_,?_,?_⟩,by omega⟩
    · unfold pointC
      have hc' := Nat.mul_le_mul_right (K+testCost ep.length+2) (show m ≤ fuel by omega)
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm _ fuel]
      have leC := Nat.mul_le_mul_left fuel (show K+testCost ep.length+2 ≤ firstC logC+2*testCost ep.length+K+4+popC by omega)
      omega
    · change (t.mem _).toNat = _
      rw [ht.sameCell 0 0 (by decide)]; exact cv.1
    · unfold rangeState
      rw [dat];exact repr
    · rw [dat];exact (sz m le_rfl).2
    · intro r hr;rw [ht.reg r hr,fv.1 r (.inl hr),ru r hr]
    · intro r ne
      have o : (s.mem (addr (slot b) 0 0)).toNat = b.2+1 := own
      have o' : (v.mem (addr (slot b) 0 0)).toNat = b.2+1 := cv.1
      rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ 4≤r by omega) with rfl|rfl|rfl|rfl|big
      · rw [ht.sameCell 0 0 (by decide)]; exact BitVec.eq_of_toNat_eq (o'.trans o.symm)
      · rw [t1,fv.1 22 (by decide),a1]
      · rw [t2,fv.1 23 (by decide),a2]
      · rw [t3,fv.1 24 (by decide),a3]
      · rw [ht.sameCell 0 r (by omega),fv.2.1 r big ne,hu r big ne]
    · intro f j lo hi
      rw [ht.sameCell f j (by omega),fv.2.2 f j (by omega) (by omega) (by omega) (by omega),other f j lo hi]
end DynApproxIdx.Main.SchedT34
namespace DynApproxIdx.Main.SchedLib

open DynBrooks DynApproxIdx.Main.MachineLemmas
open DynApproxIdx.Main.RangeTree.RAM (Prim Block State Exec view put)
open DynApproxIdx.Main.NativeDyadicScheduler

variable {w : ℕ}

theorem badd {K d a b x y : ℕ} (s : State w) (hd : d < 128)
    (ha : (s.mem a).toNat = x) (hb : (s.mem b).toNat = y) (h : x+y < 2^w) :
    ∃ t, SExec w K (.prim (.add d a b)) s 1 t ∧ (t.mem d).toNat = x+y ∧
      ∀ c, c ≠ d → t.mem c = s.mem c := by
  have ok : PrimSafe K (.add d a b) s := hd
  refine ⟨_,.prim ok (eval_eq _ (primStr_of_safe K _ s ok) s),?_,?_⟩
  · change (Function.update s.mem d (s.mem a+s.mem b) d).toNat = _
    rw [val_update_self,toNat_add_of_lt _ _ (by rw [ha,hb];exact h),ha,hb]
  · intro c ne;exact val_update_ne _ _ ne

theorem bload {K d a x y : ℕ} (s : State w) (hd : d < 128)
    (ha : (s.mem a).toNat = x) (hb : (s.mem x).toNat = y) :
    ∃ t, SExec w K (.prim (.load d a)) s 1 t ∧ (t.mem d).toNat = y ∧
      ∀ c, c ≠ d → t.mem c = s.mem c := by
  have ok : PrimSafe K (.load d a) s := hd
  refine ⟨_,.prim ok (eval_eq _ (primStr_of_safe K _ s ok) s),?_,?_⟩
  · change (Function.update s.mem d (s.mem (s.mem a).toNat) d).toNat = _
    rw [val_update_self,ha,hb]
  · intro c ne;exact val_update_ne _ _ ne

theorem bsub {K d a b : ℕ} (s : State w) (hd : d < 128) :
    ∃ t, SExec w K (.prim (.sub d a b)) s 1 t ∧ t.mem d = s.mem a - s.mem b ∧
      ∀ c, c ≠ d → t.mem c = s.mem c := by
  have ok : PrimSafe K (.sub d a b) s := hd
  refine ⟨_,.prim ok (eval_eq _ (primStr_of_safe K _ s ok) s),?_,?_⟩
  · exact val_update_self _ _ _
  · intro c ne;exact val_update_ne _ _ ne

theorem bstore {K a b f i : ℕ} (s : State w) (hf : f ≤ 7)
    (ha : (s.mem a).toNat = addr K f i) :
    ∃ t, SExec w K (.prim (.store a b)) s 1 t ∧
      t.mem = Function.update s.mem (addr K f i) (s.mem b) ∧
      ∀ c, c < 128 → t.mem c = s.mem c := by
  have ok : PrimSafe K (.store a b) s := Or.inr ⟨f,hf,i,ha⟩
  refine ⟨_,.prim ok (eval_eq _ (primStr_of_safe K _ s ok) s),?_,?_⟩
  · change Function.update s.mem (s.mem a).toNat (s.mem b) = _
    rw [ha]
  · intro c lt
    change Function.update s.mem (s.mem a).toNat (s.mem b) c = _
    rw [ha,val_update_ne _ _ (by unfold addr;omega : c ≠ addr K f i)]

end DynApproxIdx.Main.SchedLib
namespace DynApproxIdx.Main.SchedLib
open DynBrooks DynApproxIdx.Main.MachineLemmas
open DynApproxIdx.Main.RangeTree.RAM (Prim Block State Exec view put)
open DynApproxIdx.Main.NativeDyadicScheduler
variable {w : ℕ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
def qInit : Block :=
  .seq (constB 6 128 8) (.seq (constB 8 0 1) (.seq (constB 10 4 3)
  (.seq (constB 12 5 3) (.seq (constB 14 1 1) (.seq (constB 3 0 1) (constB 4 3 2))))))

def qRead : Block :=
  .seq (cellAddrB 18 8 10 16 17) (.seq (.prim (.load 19 18))
  (.seq (cellAddrB 20 8 12 16 17) (.seq (.prim (.load 21 20)) (.prim (.sub 23 19 21)))))

def qPop : Block :=
  .seq (cellAddrB 20 12 19 16 17) (.seq (.prim (.load 2 20))
  (.seq (.prim (.add 19 19 14)) (.prim (.store 18 19))))

def qCount : Block := .seq (cellAddrB 20 4 2 16 17) (.prim (.load 3 20))

def qDispatch : Block := .seq qInit (.seq (.prim (.sub 23 1 14))
  (.branch 23 (.seq qRead (.branch 23 (.seq qPop qCount) .skip)) qCount))

def qFrame (s t : State w) := ∀ a, 128 ≤ a → t.mem a=s.mem a
def qRegs (s : State w) (K : ℕ) :=
  (s.mem 0).toNat=K ∧ (s.mem 6).toNat=128 ∧ (s.mem 8).toNat=0 ∧
  (s.mem 10).toNat=4 ∧ (s.mem 12).toNat=5 ∧ (s.mem 14).toNat=1 ∧ (s.mem 4).toNat=3

theorem qInit_run (K : ℕ) (hw : 8 ≤ w) (s0 : State w) (hk : (s0.mem 0).toNat=K) :
    ∃ t m, SExec w K qInit s0 m t ∧ m ≤ 100 ∧ qRegs t K ∧ t.mem 1=s0.mem 1 ∧ t.mem 2=s0.mem 2 ∧
      (t.mem 3).toNat=0 ∧ qFrame s0 t := by
  have big : 256 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  obtain ⟨s1,e1,v1,f1,_⟩ := constB_spec (k:=K) (r:=6) (n:=128) (f:=8) (by decide) (by omega) (by decide) (by omega) s0
  have m1 : (constF 6 8 128).length ≤ 17 := by decide
  obtain ⟨s2,e2,v2,f2,_⟩ := constB_spec (k:=K) (r:=8) (n:=0) (f:=1) (by decide) (by omega) (by decide) (by omega) s1
  have m2 : (constF 8 1 0).length ≤ 3 := by decide
  obtain ⟨s3,e3,v3,f3,_⟩ := constB_spec (k:=K) (r:=10) (n:=4) (f:=3) (by decide) (by omega) (by decide) (by omega) s2
  have m3 : (constF 10 3 4).length ≤ 7 := by decide
  obtain ⟨s4,e4,v4,f4,_⟩ := constB_spec (k:=K) (r:=12) (n:=5) (f:=3) (by decide) (by omega) (by decide) (by omega) s3
  have m4 : (constF 12 3 5).length ≤ 7 := by decide
  obtain ⟨s5,e5,v5,f5,_⟩ := constB_spec (k:=K) (r:=14) (n:=1) (f:=1) (by decide) (by omega) (by decide) (by omega) s4
  have m5 : (constF 14 1 1).length ≤ 3 := by decide
  obtain ⟨s6,e6,v6,f6,_⟩ := constB_spec (k:=K) (r:=3) (n:=0) (f:=1) (by decide) (by omega) (by decide) (by omega) s5
  have m6 : (constF 3 1 0).length ≤ 3 := by decide
  obtain ⟨s7,e7,v7,f7,_⟩ := constB_spec (k:=K) (r:=4) (n:=3) (f:=2) (by decide) (by omega) (by decide) (by omega) s6
  have m7 : (constF 4 2 3).length ≤ 5 := by decide
  refine ⟨s7,_,.seq e1 (.seq e2 (.seq e3 (.seq e4 (.seq e5 (.seq e6 (e7)))))),by omega,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · rw [f7 0 (by decide) (by decide), f6 0 (by decide) (by decide), f5 0 (by decide) (by decide), f4 0 (by decide) (by decide), f3 0 (by decide) (by decide), f2 0 (by decide) (by decide), f1 0 (by decide) (by decide), hk]
  · rw [f7 6 (by decide) (by decide), f6 6 (by decide) (by decide), f5 6 (by decide) (by decide), f4 6 (by decide) (by decide), f3 6 (by decide) (by decide), f2 6 (by decide) (by decide), v1]
  · rw [f7 8 (by decide) (by decide), f6 8 (by decide) (by decide), f5 8 (by decide) (by decide), f4 8 (by decide) (by decide), f3 8 (by decide) (by decide), v2]
  · rw [f7 10 (by decide) (by decide), f6 10 (by decide) (by decide), f5 10 (by decide) (by decide), f4 10 (by decide) (by decide), v3]
  · rw [f7 12 (by decide) (by decide), f6 12 (by decide) (by decide), f5 12 (by decide) (by decide), v4]
  · rw [f7 14 (by decide) (by decide), f6 14 (by decide) (by decide), v5]
  · exact v7
  · rw [f7 1 (by decide) (by decide), f6 1 (by decide) (by decide), f5 1 (by decide) (by decide), f4 1 (by decide) (by decide), f3 1 (by decide) (by decide), f2 1 (by decide) (by decide), f1 1 (by decide) (by decide)]
  · rw [f7 2 (by decide) (by decide), f6 2 (by decide) (by decide), f5 2 (by decide) (by decide), f4 2 (by decide) (by decide), f3 2 (by decide) (by decide), f2 2 (by decide) (by decide), f1 2 (by decide) (by decide)]
  · rw [f7 3 (by decide) (by decide), v6]
  · intro a ha;rw [f7 a (by omega) (by omega), f6 a (by omega) (by omega), f5 a (by omega) (by omega), f4 a (by omega) (by omega), f3 a (by omega) (by omega), f2 a (by omega) (by omega), f1 a (by omega) (by omega)]
variable {K h len bound id count : ℕ}

theorem qCount_run (hw : 8 ≤ w) (s : State w) (hr : qRegs s K)
    (hi : (s.mem 2).toNat=id) (hf : addr K 3 id < 2^w) (hv : (s.mem (addr K 3 id)).toNat=count) :
    ∃ t n, SExec w K qCount s n t ∧ n ≤ 14 ∧ (t.mem 0).toNat=K ∧
      (t.mem 2).toNat=id ∧ (t.mem 3).toNat=count ∧ qFrame s t := by
  obtain ⟨hk,h6,_,_,_,_,h22⟩ := hr
  obtain ⟨u,m,e,b,v,f,_⟩ := cellAddrB_spec (out:=20) (fr:=4) (ir:=2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) s hk h6 h22 hi hf
  obtain ⟨t,g,j,r⟩ := bload (K:=K) (d:=3) u (by decide) v (y:=count)
    (by rw [f _ (by unfold addr;omega) (by unfold addr;omega) (by unfold addr;omega),hv])
  refine ⟨t,_,.seq e g,by omega,?_,?_,j,?_⟩
  · rw [r _ (by decide),f _ (by decide) (by decide) (by decide),hk]
  · rw [r _ (by decide),f _ (by decide) (by decide) (by decide),hi]
  · intro a ha;rw [r _ (by omega),f _ (by omega) (by omega) (by omega)]

theorem qRead_run (hw : 8 ≤ w) (s : State w) (hr : qRegs s K)
    (hf : addressFits w K bound) (hb : 8 < bound)
    (hh : (s.mem (addr K 0 4)).toNat=h) (ht : (s.mem (addr K 0 5)).toNat=h+len)
    (hl : h+len < bound) :
    ∃ t n, SExec w K qRead s n t ∧ n ≤ 29 ∧ qRegs t K ∧ t.mem 2=s.mem 2 ∧ (t.mem 3)=s.mem 3 ∧
      (t.mem 18).toNat=addr K 0 4 ∧ (t.mem 19).toNat=h ∧
      (t.mem 23).msb=decide (0 < len) ∧ qFrame s t := by
  obtain ⟨hk,h6,h8,h10,h12,h14,h22⟩ := hr
  obtain ⟨u,m,e,b,v,f,_⟩ := cellAddrB_spec (out:=18) (fr:=8) (ir:=10)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) s hk h6 h8 h10
    (hf 0 (by decide) 4 (by omega))
  obtain ⟨x,g,j,r⟩ := bload (K:=K) (d:=19) u (by decide) v (y:=h)
    (by rw [f _ (by unfold addr;omega) (by unfold addr;omega) (by unfold addr;omega),hh])
  have fx (i : ℕ) (h1 : i<16 ∨ 128 ≤ i) : x.mem i=s.mem i := by
    rw [r _ (by omega),f _ (by omega) (by omega) (by omega)]
  obtain ⟨y,n,ey,by',vy,fy,_⟩ := cellAddrB_spec (out:=20) (fr:=8) (ir:=12)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) x
    (by rw [fx 0 (by decide),hk]) (by rw [fx 6 (by decide),h6]) (by rw [fx 8 (by decide),h8])
    (by rw [fx 12 (by decide),h12]) (hf 0 (by decide) 5 (by omega))
  obtain ⟨z,ez,vz,fz⟩ := bload (K:=K) (d:=21) y (by decide) vy (y:=h+len)
    (by rw [fy _ (by unfold addr;omega) (by unfold addr;omega) (by unfold addr;omega),fx _ (by unfold addr;omega),ht])
  obtain ⟨t,et,vt,ft⟩ := bsub (K:=K) (d:=23) (a:=19) (b:=21) z (by decide)
  have j' : (z.mem 19).toNat=h := by rw [fz _ (by decide),fy _ (by decide) (by decide) (by decide),j]
  have small : h+len < 2^(w-1) := by
    have f' := hf 0 (by decide) _ hl
    unfold addr at f'
    have hp := (pair_half (by omega : 2 ≤ w) (show Nat.pair K (Nat.pair 0 (h+len)) < 2^w by omega)).2
    exact (Nat.right_le_pair 0 _).trans_lt hp
  have fr (i : ℕ) (a : i<16 ∨ i=4 ∨ 128 ≤ i) : t.mem i=s.mem i := by
    rw [ft _ (by omega),fz _ (by omega),fy _ (by omega) (by omega) (by omega),
      r _ (by omega),f _ (by omega) (by omega) (by omega)]
  refine ⟨t,_,.seq e (.seq g (.seq ey (.seq ez et))),by omega,?_,fr _ (by decide),fr _ (by decide),?_,?_,?_,fun i a => fr i (by omega)⟩
  · unfold qRegs
    simp only [fr 0 (by decide),fr 6 (by decide),fr 8 (by decide),fr 10 (by decide),fr 12 (by decide),fr 14 (by decide),fr 4 (by decide)]
    exact ⟨hk,h6,h8,h10,h12,h14,h22⟩
  · rw [ft _ (by decide),fz _ (by decide),fy _ (by decide) (by decide) (by decide),r _ (by decide),v]
  · rw [ft _ (by decide),j']
  · rw [vt,msb_sub_lt (by omega) _ _ (by omega) (by omega),j',vz]
    exact decide_eq_decide.mpr (by omega)

theorem qPop_run (hw : 8 ≤ w) (s : State w) (hr : qRegs s K)
    (hf : addressFits w K bound) (lh : h+1 < bound)
    (a18 : (s.mem 18).toNat=addr K 0 4) (a19 : (s.mem 19).toNat=h)
    (hv : (s.mem (addr K 5 h)).toNat=id) :
    ∃ t n, SExec w K qPop s n t ∧ n ≤ 16 ∧ qRegs t K ∧
      (t.mem 2).toNat=id ∧ (t.mem (addr K 0 4)).toNat=h+1 ∧
      ∀ i, 128 ≤ i → i ≠ addr K 0 4 → t.mem i=s.mem i := by
  obtain ⟨hk,h6,h8,h10,h12,h14,h4⟩ := hr
  obtain ⟨u,m,e,b,v,f,_⟩ := cellAddrB_spec (out:=20) (fr:=12) (ir:=19)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) s hk h6 h12 a19
    (hf 5 (by decide) h (by omega))
  obtain ⟨x,g,j,r⟩ := bload (K:=K) (d:=2) u (by decide) v (y:=id)
    (by rw [f _ (by unfold addr;omega) (by unfold addr;omega) (by unfold addr;omega),hv])
  have fit : h+1 < 2^w := by
    have p := hf 0 (by decide) _ lh
    have v := (Nat.right_le_pair 0 (h+1)).trans (Nat.right_le_pair K _)
    unfold addr at p
    omega
  obtain ⟨y,ey,vy,fy⟩ := badd (K:=K) (d:=19) (a:=19) (b:=14) x (by decide)
    (by rw [r _ (by decide), f _ (by decide) (by decide) (by decide),a19])
    (by rw [r _ (by decide), f _ (by decide) (by decide) (by decide),h14]) fit
  obtain ⟨z,ez,vz,fz⟩ := bstore (K:=K) (a:=18) (b:=19) (f:=0) (i:=4) y (by decide)
    (by rw [fy _ (by decide), r _ (by decide), f _ (by decide) (by decide) (by decide),a18])
  have fr (i : ℕ) (lo : i < 16) (ne : i ≠ 2) : z.mem i=s.mem i := by
    rw [fz _ (by omega),fy _ (by omega),r _ (by omega),f _ (by omega) (by omega) (by omega)]
  refine ⟨z,_,.seq e (.seq g (.seq ey ez)),by omega,?_,?_,?_,?_⟩
  · unfold qRegs
    simp (disch := decide) only [fr]
    exact ⟨hk,h6,h8,h10,h12,h14,h4⟩
  · rw [fz _ (by decide),fy _ (by decide),j]
  · rw [vz,Function.update_self,vy]
  · intro i lo ne
    rw [vz,Function.update_of_ne ne,fy _ (by omega),r _ (by omega),f _ (by omega) (by omega) (by omega)]

def qMarshal : Block := .seq qDispatch (.prim (.sub 1 1 1))

def QPost (K h : ℕ) (st : ErrataRebuild.State) (a : ErrataRebuild.Action)
    (pts : List PairedStaticRectangles.Point) (s t : State w) :=
  (t.mem 0).toNat=K ∧
  (t.mem 2).toNat=(ErrataRebuild.target st a).getD 0 ∧
  (t.mem 3).toNat=(ErrataRebuild.target st a).elim 0 (fun id => (PairedStaticRectangles.pointIDs pts id).length) ∧
  (t.mem (addr K 0 4)).toNat=h+(st.pending.length-(ErrataRebuild.step st a).pending.length) ∧
  ∀ i, 128 ≤ i → i ≠ addr K 0 4 → t.mem i=s.mem i

theorem qDispatch_run {st : ErrataRebuild.State} {a : ErrataRebuild.Action} {pts : List PairedStaticRectangles.Point}
    (hw : 8 ≤ w) (s : State w) (hk : (s.mem 0).toNat=K)
    (ha : a ≠ .idle) (tag : (s.mem 1).toNat=(editCode a).1) (arg : (s.mem 2).toNat=(editCode a).2)
    (hf : addressFits w K bound) (hb : 8 < bound)
    (hh : (s.mem (addr K 0 4)).toNat=h) (ht : (s.mem (addr K 0 5)).toNat=h+st.pending.length)
    (hl : h+st.pending.length < bound)
    (headval : ∀ x xs, st.pending=x::xs → (s.mem (addr K 5 h)).toNat=x)
    (point : ∀ x, ErrataRebuild.target st a=some x → x<bound ∧
      (s.mem (addr K 3 x)).toNat=(PairedStaticRectangles.pointIDs pts x).length) :
    ∃ t n, SExec w K qDispatch s n t ∧ n ≤ 165 ∧ QPost K h st a pts s t := by
  obtain ⟨u,m,e,cm,hr,r1,r2,r3,fu⟩ := qInit_run K hw s hk
  obtain ⟨x,ex,vx,fx⟩ := bsub (K:=K) (d:=23) (a:=1) (b:=14) u (by decide)
  have fr : qFrame s x := by intro i hi;rw [fx i (by omega),fu i hi]
  have rg : qRegs x K := by
    unfold qRegs
    simp (disch := decide) only [fx]
    exact hr
  have j2 : (x.mem 2).toNat=(editCode a).2 := by rw [fx 2 (by decide),r2,arg]
  have test : (x.mem 23).msb=decide ((editCode a).1<1) := by
    have gt : 128 ≤ 2^(w-1) := Nat.pow_le_pow_right (show 0 < 2 by decide) (by omega : 7≤w-1)
    have one := hr.2.2.2.2.2.1
    have sm : (editCode a).1≤2 := by cases a <;> simp [editCode]
    rw [vx,msb_sub_lt (by omega) _ _ (by rw [r1,tag];omega) (by omega),r1,tag,one]
  cases a with
  | idle => contradiction
  | erase id =>
    obtain ⟨li,ct⟩ := point id rfl
    obtain ⟨z,n,ez,cz,kz,iz,nz,fz⟩ := qCount_run hw x rg (id:=id) j2 (hf 3 (by decide) id li)
      (count:=(PairedStaticRectangles.pointIDs pts id).length) (by rw [fr _ (by unfold addr;omega),ct])
    refine ⟨z,_,.seq e (.seq ex (.no test ez)),by omega,kz,iz,nz,?_,?_⟩
    · rw [fz _ (by unfold addr;omega),fr _ (by unfold addr;omega),hh];simp [ErrataRebuild.step]
    · intro i hi _; exact (fz i hi).trans (fr i hi)
  | insertionTick =>
    obtain ⟨y,n,ey,cy,ry,y2,y3,y18,y19,ty,fy⟩ := qRead_run hw x rg hf hb
      (h:=h) (len:=st.pending.length) (by rw [fr _ (by unfold addr;omega),hh])
      (by rw [fr _ (by unfold addr;omega),ht]) hl
    cases hp : st.pending with
    | nil =>
      rw [hp] at ty
      refine ⟨y,_,.seq e (.seq ex (.yes test (.seq ey (.no ty (.skip _))))),by omega,ry.1,?_,?_,?_,?_⟩
      · rw [y2,j2];simp [ErrataRebuild.target,hp,editCode]
      · rw [y3,fx _ (by decide),r3];simp [ErrataRebuild.target,hp]
      · rw [fy _ (by unfold addr;omega),fr _ (by unfold addr;omega),hh];simp [ErrataRebuild.step,hp]
      · intro i hi _;exact (fy i hi).trans (fr i hi)
    | cons id xs =>
      rw [hp,List.length_cons] at hl ty
      obtain ⟨li,ct⟩ := point id (by simp [ErrataRebuild.target,hp])
      obtain ⟨z,o,ez,cz,rz,z2,zh,fz⟩ := qPop_run hw y ry hf (h:=h) (id:=id) (by omega) y18 y19
        (by rw [fy _ (by unfold addr;omega),fr _ (by unfold addr;omega),headval id xs hp])
      have ne : addr K 3 id ≠ addr K 0 4 := by
        intro eq
        have p := Nat.pair_eq_pair.mp (Nat.add_left_cancel eq)
        have q := Nat.pair_eq_pair.mp p.2
        omega
      obtain ⟨t,j,et,cj,kt,it,nt,ft⟩ := qCount_run hw z rz z2 (hf 3 (by decide) id li)
        (count:=(PairedStaticRectangles.pointIDs pts id).length)
        (by rw [fz _ (by unfold addr;omega) ne,fy _ (by unfold addr;omega),fr _ (by unfold addr;omega),ct])
      refine ⟨t,_,.seq e (.seq ex (.yes test (.seq ey (.yes ty (.seq ez et))))),by omega,kt,?_,?_,?_,?_⟩
      · simp [it,ErrataRebuild.target,hp]
      · simp [nt,ErrataRebuild.target,hp]
      · rw [ft _ (by unfold addr;omega),zh];simp [ErrataRebuild.step,hp]
      · intro i hi neq;rw [ft _ hi,fz _ hi neq,fy _ hi,fr _ hi]

def qOrdinal : Block := .seq (constB 6 128 8) (.seq (constB 8 4 3)
  (.seq (pairP 19 2 1 17) (.seq (cellAddrB 20 8 19 16 17) (.prim (.load 21 20)))))

theorem qOrdinal_run {i p : ℕ} (hw : 8 ≤ w) (s : State w)
    (hk : (s.mem 0).toNat=K) (hi : (s.mem 1).toNat=i) (hid : (s.mem 2).toNat=id)
    (fit : addr K 4 (Nat.pair id i) < 2^w)
    (val : (s.mem (addr K 4 (Nat.pair id i))).toNat=p) :
    ∃ t n, SExec w K qOrdinal s n t ∧ n ≤ 45 ∧
      (t.mem 21).toNat=p ∧ ∀ j, j<4 ∨ 128≤j → t.mem j=s.mem j := by
  have big : 256 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  have hp : Nat.pair id i < 2^w := by
    have g := (Nat.right_le_pair 4 (Nat.pair id i)).trans (Nat.right_le_pair K _)
    unfold addr at fit
    omega
  obtain ⟨u,eu,vu,fu,_⟩ := constB_spec (k:=K) (r:=6) (n:=128) (f:=8) (by decide) (by omega) (by decide) (by omega) s
  obtain ⟨v,ev,vv,fv,_⟩ := constB_spec (k:=K) (r:=8) (n:=4) (f:=3) (by decide) (by omega) (by decide) (by omega) u
  have a : (constF 6 8 128).length ≤ 17 := by decide
  have b : (constF 8 3 4).length ≤ 7 := by decide
  have fr (j : ℕ) (h : j<4 ∨ 128≤j) : v.mem j=s.mem j := by
    rw [fv _ (by omega) (by omega),fu _ (by omega) (by omega)]
  obtain ⟨x,m,ex,cx,vx,fx,_⟩ := pairP_sexec (k:=K) (out:=19) (a:=2) (b:=1) (t:=17)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) v
    (by rw [fr _ (by decide),hid]) (by rw [fr _ (by decide),hi]) hp
  obtain ⟨y,n,ey,cy,vy,fy,_⟩ := cellAddrB_spec (out:=20) (fr:=8) (ir:=19)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) x
    (by rw [fx _ (by decide) (by decide),fr _ (by decide),hk])
    (by rw [fx _ (by decide) (by decide),fv _ (by decide) (by decide),vu])
    (by rw [fx _ (by decide) (by decide),vv]) vx fit
  have F (j : ℕ) (h : j<4 ∨ 128≤j) : y.mem j=s.mem j := by
    rw [fy _ (by omega) (by omega) (by omega),fx _ (by omega) (by omega),fr _ h]
  obtain ⟨z,ez,vz,fz⟩ := bload (K:=K) (d:=21) y (by decide) vy (y:=p) (by rw [F _ (by unfold addr;omega),val])
  refine ⟨z,_,.seq eu (.seq ev (.seq ex (.seq ey ez))),by omega,vz,?_⟩
  intro j h;rw [fz _ (by omega),F _ h]

theorem qMarshal_run {st : ErrataRebuild.State} {a : ErrataRebuild.Action}
    {pts : List PairedStaticRectangles.Point} {b : DelayedDyadicCover.Block}
    (hw : 8 ≤ w) (s : Config w) (ha : a ≠ .idle)
    (arg : args s [slot b,(editCode a).1,(editCode a).2])
    (hf : addressFits w (slot b) bound) (hb : 8 < bound)
    (queue : queued s b h st.pending) (hl : h+st.pending.length < bound)
    (point : ∀ x, ErrataRebuild.target st a=some x → x<bound ∧ pointList s b pts x) :
    ∃ t n, SExec w (slot b) qMarshal (view s) n t ∧ n ≤ 166 ∧ (t.mem 1).toNat=0 ∧
      QPost (slot b) h st a pts (view s) t := by
  obtain ⟨u,m,e,c,k,i,cnt,head,fr⟩ := qDispatch_run (st:=st) (h:=h) (pts:=pts) hw (view s)
    (arg 0 (slot b) rfl) ha (arg 1 _ (show [slot b,(editCode a).1,(editCode a).2][1]? = some (editCode a).1 from rfl))
    (arg 2 _ (show [slot b,(editCode a).1,(editCode a).2][2]? = some (editCode a).2 from rfl))
    hf hb queue.1 queue.2.1 hl
    (by intro x xs hx; have v := queue.2.2 0 x (by rw [hx];rfl);rw [Nat.add_zero] at v;exact v)
    (fun x hx => ⟨(point x hx).1,(point x hx).2.1⟩)
  obtain ⟨t,g,j,f⟩ := bsub (K:=slot b) (d:=1) (a:=1) (b:=1) u (by decide)
  refine ⟨t,_,.seq e g,by omega,?_,?_,?_,?_,?_,?_⟩
  · simp [j]
  · rw [f _ (by decide),k]
  · rw [f _ (by decide),i]
  · rw [f _ (by decide),cnt]
  · rw [f _ (by unfold addr;omega),head]
  · intro x lo ne;rw [f _ (by omega),fr x lo ne]

end DynApproxIdx.Main.SchedLib
namespace DynApproxIdx.Main.SchedT34
open DynBrooks NativeDyadicScheduler SchedLib
open PairedStaticRectangles (Point pointIDs)
open RangeTree.RAM (view)
set_option maxHeartbeats 1200000

theorem q_pending (st : ErrataRebuild.State) (a : ErrataRebuild.Action) :
    let rest := (ErrataRebuild.step st a).pending
    rest.length ≤ st.pending.length ∧
    st.pending.drop (st.pending.length-rest.length) = rest := by
  cases a with
  | insertionTick =>
    cases e : st.pending <;> simp [ErrataRebuild.step,e]
  | erase => simp [ErrataRebuild.step]
  | idle => simp [ErrataRebuild.step]

theorem qMarshalSpec {w h A : ℕ} {st : ErrataRebuild.State} {a : ErrataRebuild.Action}
    {pts : List Point} {b : DelayedDyadicCover.Block} {L : Locs} {S : Set ℕ} {V : ℕ}
    (hw : 8 ≤ w) (s : Config w) (ha : a ≠ .idle)
    (arg : args s [slot b,(editCode a).1,(editCode a).2])
    (hf : addressFits w (slot b) A) (hb : 8 < A)
    (queue : queued s b h st.pending) (hl : h+st.pending.length < A)
    (point : ∀ x, ErrataRebuild.target st a=some x → x<A ∧ pointList s b pts x ∧
      ∀ j < (pointIDs pts x).length, Nat.pair x j < A)
    (own : owner s b) (log : payloadLog s b L) (range : rangeState s b pts S)
    (tail : ∀ i ≥ V, data s (slot b) i = 0) :
    let id := (ErrataRebuild.target st a).getD 0
    let ps := (ErrataRebuild.target st a).elim [] (pointIDs pts)
    let rest := (ErrataRebuild.step st a).pending
    let head' := h + (st.pending.length-rest.length)
    ∃ t n, SExec w (slot b) qMarshal (view s) n t ∧ n ≤ 166 ∧
      (t.mem 0).toNat=slot b ∧ (t.mem 1).toNat=0 ∧ (t.mem 2).toNat=id ∧ (t.mem 3).toNat=ps.length ∧
      owner (host t) b ∧ queued (host t) b head' rest ∧ payloadLog (host t) b L ∧
      rangeState (host t) b pts S ∧ (∀ i ≥ V, data (host t) (slot b) i=0) ∧
      (∀ j p, ps[j]? = some p → Nat.pair id j < A ∧ word (host t) (slot b) 4 (Nat.pair id j)=p) ∧
      (∀ i, 128 ≤ i → i ≠ addr (slot b) 0 4 → t.mem i = s.mem i) := by
  intro id ps rest head'
  obtain ⟨t,n,e,c,z,k,i,cnt,head,fr⟩ := qMarshal_run (st:=st) (a:=a) (pts:=pts) hw s ha arg hf hb
    queue hl (fun x hx => ⟨(point x hx).1,(point x hx).2.1⟩)
  have keep (f i : ℕ) (h : f ≠ 0 ∨ i ≠ 4) :
      t.mem (addr (slot b) f i) = s.mem (addr (slot b) f i) :=
    fr _ (addr_ge ..) (by intro eq;rw [addr_eq_iff] at eq;omega)
  have kp (f i : ℕ) (h : f ≠ 0) := keep f i (.inl h)
  have hdr (i : ℕ) (h : i ≠ 4) := keep 0 i (.inr h)
  have dat : data (host t) (slot b) = data s (slot b) := funext fun i => kp 1 i (by decide)
  refine ⟨t,n,e,c,k,z,i,?_,?_,?_,?_,?_,?_,?_,fr⟩
  · unfold ps;rw [cnt];cases ErrataRebuild.target st a <;> rfl
  · simpa only [owner,word,host,hdr 0 (by decide)] using own
  · have hle : rest.length ≤ st.pending.length := (q_pending st a).1
    have drop : st.pending.drop (st.pending.length-rest.length) = rest := (q_pending st a).2
    refine ⟨head,?_,?_⟩
    · simp only [word,host,hdr 5 (by decide)]
      have endq : (s.mem (addr (slot b) 0 5)).toNat = h + st.pending.length := queue.2.1
      unfold head';omega
    · intro j p hp
      rw [← drop,List.getElem?_drop] at hp
      have q := queue.2.2 _ p hp
      simpa only [word,host,kp 5 _ (by decide),head',Nat.add_assoc] using q
  · obtain ⟨l,nd,entries,cover,tailzero,back⟩ := log
    refine ⟨?_,nd,?_,?_,?_,?_⟩
    · simpa only [word,host,hdr 7 (by decide)] using l
    · intro j f d h;simp only [word,host,kp 6 _ (by decide),kp 7 _ (by decide)];exact entries j f d h
    · intro f j lo hi ne;exact cover f j lo hi (fun eq => ne ((kp f j (by omega)).trans eq))
    · intro j hj;exact (kp 6 j (by decide)).trans (tailzero j hj)
    · intro j ne;exact back j (fun eq => ne ((kp 7 j (by decide)).trans eq))
  · simpa only [rangeState,RangeTree.Represents,dat] using range
  · rw [dat];exact tail
  · intro j p hp
    unfold ps at hp
    unfold id
    cases hx : ErrataRebuild.target st a with
    | none => simp [hx] at hp
    | some x =>
      simp only [hx,Option.elim_some] at hp
      refine ⟨(point x hx).2.2 j (List.getElem?_eq_some_iff.mp hp).choose,?_⟩
      simpa only [Option.getD_some,word,host,kp 4 _ (by decide)] using (point x hx).2.1.2 j p hp
end DynApproxIdx.Main.SchedT34

namespace DynApproxIdx.Main.SchedT34
open DynBrooks DynApproxIdx.Main.NativeDyadicScheduler
open DynApproxIdx.Main.PairedStaticRectangles (Point livePoints pointIDs pointOpLog)
open DynApproxIdx.Main.DelayedDyadicCover (Block)

/-! ### `pointIDs` -/

theorem mem_pointIDs {pts : List Point} {id i : ℕ} :
    i ∈ pointIDs pts id ↔ i < pts.length ∧ (pts[i]?.map fun p => p.2.2) = some id := by
  unfold pointIDs
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]

theorem pointIDs_nodup (pts : List Point) (id : ℕ) : (pointIDs pts id).Nodup := by
  unfold pointIDs
  exact (List.nodup_range).filter _

theorem pointIDs_length_le (pts : List Point) (id : ℕ) : (pointIDs pts id).length ≤ pts.length := by
  unfold pointIDs
  simpa using List.length_filter_le _ (List.range pts.length)

/-- Live points are indices of `pts` (`EraseKernel` needs `S ⊆ {j | j < pts.length}`). -/
theorem livePoints_lt {pts : List Point} {live : Set ℕ} {i : ℕ} (h : i ∈ livePoints pts live) :
    i < pts.length := by
  obtain ⟨p, hp, _⟩ := h
  exact (List.getElem?_eq_some_iff.mp hp).1

theorem livePoints_subset (pts : List Point) (live : Set ℕ) :
    livePoints pts live ⊆ {j | j < pts.length} := fun _ h => livePoints_lt h

/-- Every point carrying a physical label is live. -/
theorem pointIDs_live {pts : List Point} {physical : Finset ℕ} {id : ℕ} (h : id ∈ physical) :
    ∀ i ∈ pointIDs pts id, i ∈ livePoints pts (physical : Set ℕ) := by
  intro i hi
  obtain ⟨_, hm⟩ := mem_pointIDs.mp hi
  cases hp : pts[i]? with
  | none => simp [hp] at hm
  | some p =>
    simp [hp] at hm
    exact ⟨p, hp, by rw [Finset.mem_coe, hm]; exact h⟩

/-! ### Queue arithmetic -/

theorem head'_tail (head len len' : ℕ) (h : len' ≤ len) :
    (head + (len - len')) + len' = head + len := by omega

/-! ### Targets of an action -/

/-- The side condition on an action in the statement of `native_dyadic_apply_point_deletes`. -/
def Allowed (s : ErrataRebuild.State) : ErrataRebuild.Action → Prop
  | .insertionTick => True
  | .erase id => id ∈ s.reference
  | .idle => False

theorem target_mem_physical {s : ErrataRebuild.State} (hI : ErrataRebuild.Invariant s)
    {a : ErrataRebuild.Action} (hA : Allowed s a) {id : ℕ}
    (hid : ErrataRebuild.target s a = some id) : id ∈ s.physical := by
  obtain ⟨_, hsub, href⟩ := hI
  cases a with
  | insertionTick =>
    simp only [ErrataRebuild.target] at hid
    cases hp : s.pending with
    | nil => simp [hp] at hid
    | cons x xs =>
      simp [hp] at hid
      subst hid
      apply hsub
      rw [List.mem_toFinset, hp]
      simp
  | erase i =>
    simp only [ErrataRebuild.target, Option.some.injEq] at hid
    subst hid
    have hi : i ∈ s.reference := hA
    rw [href] at hi
    exact (Finset.mem_sdiff.mp hi).1
  | idle => exact hA.elim

/-! ### Deletions of a point list -/

theorem validFrom_dels : ∀ (l : List ℕ) (S : Set ℕ), l.Nodup → (∀ i ∈ l, i ∈ S) →
    RRValidFrom S (l.map RROp.del)
  | [], S, _, _ => by simp [RRValidFrom]
  | i :: l, S, hnd, hS => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, RRValidFrom, RROp.Valid, RROp.apply]
    refine ⟨hS i (by simp), validFrom_dels l (S \ {i}) hnd.2 ?_⟩
    intro j hj
    refine ⟨hS j (by simp [hj]), ?_⟩
    intro h
    rw [Set.mem_singleton_iff] at h
    subst h
    exact hnd.1 hj

theorem foldl_dels (l : List ℕ) (S : Set ℕ) :
    (l.map RROp.del).foldl (fun S o => o.apply S) S = S \ {i | i ∈ l} := by
  induction l generalizing S with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [ih,RROp.apply]
    ext x
    simp only [Set.mem_diff, Set.mem_singleton_iff, Set.mem_setOf_eq, List.mem_cons]
    tauto

theorem livePoints_erase (pts : List Point) (physical : Finset ℕ) (id : ℕ) :
    livePoints pts (physical : Set ℕ) \ {i | i ∈ pointIDs pts id} =
      livePoints pts ((physical.erase id : Finset ℕ) : Set ℕ) := by
  ext x
  simp only [livePoints, Set.mem_diff, Set.mem_setOf_eq, mem_pointIDs, Finset.mem_coe,
    Finset.mem_erase]
  constructor
  · rintro ⟨⟨p, hp, hm⟩, hn⟩
    refine ⟨p, hp, ?_, hm⟩
    intro hid
    apply hn
    refine ⟨(List.getElem?_eq_some_iff.mp hp).1, ?_⟩
    simp [hp, hid]
  · rintro ⟨p, hp, hne, hm⟩
    refine ⟨⟨p, hp, hm⟩, ?_⟩
    rintro ⟨_, h⟩
    simp [hp] at h
    exact hne h

/-- Validity clause of the conclusion of Target 3. -/
theorem opLog_valid (pts : List Point) {s : ErrataRebuild.State} (hI : ErrataRebuild.Invariant s)
    {a : ErrataRebuild.Action} (hA : Allowed s a) :
    RRValidFrom (livePoints pts (s.physical : Set ℕ)) (pointOpLog pts s [a]) := by
  cases hT : ErrataRebuild.target s a with
  | none => simp [pointOpLog, hT, RRValidFrom]
  | some id =>
    have hmem := target_mem_physical hI hA hT
    have : pointOpLog pts s [a] = (pointIDs pts id).map RROp.del := by
      simp [pointOpLog, hT]
    rw [this]
    exact validFrom_dels _ _ (pointIDs_nodup pts id) (pointIDs_live hmem)

/-- The set clause `ops.foldl … = livePoints pts state'.physical` of Target 3. -/
theorem opLog_apply (pts : List Point) (s : ErrataRebuild.State) {a : ErrataRebuild.Action}
    (hA : Allowed s a) :
    (pointOpLog pts s [a]).foldl (fun S op => op.apply S) (livePoints pts (s.physical : Set ℕ)) =
      livePoints pts ((ErrataRebuild.step s a).physical : Set ℕ) := by
  cases a with
  | insertionTick =>
    cases hp : s.pending with
    | nil => simp [pointOpLog, ErrataRebuild.target, ErrataRebuild.step, hp]
    | cons x xs =>
      have : pointOpLog pts s [.insertionTick] = (pointIDs pts x).map RROp.del := by
        simp [pointOpLog, ErrataRebuild.target, hp, ErrataRebuild.step]
      rw [this, foldl_dels, livePoints_erase]
      simp [ErrataRebuild.step, hp]
  | erase i =>
    have : pointOpLog pts s [.erase i] = (pointIDs pts i).map RROp.del := by
      simp [pointOpLog, ErrataRebuild.target, ErrataRebuild.step]
    rw [this, foldl_dels, livePoints_erase]
    simp [ErrataRebuild.step]
  | idle => exact hA.elim

/-- Queue length after the action (tick pops one iff pending nonempty). -/
theorem step_pending_length_le (s : ErrataRebuild.State) (a : ErrataRebuild.Action) :
    (ErrataRebuild.step s a).pending.length ≤ s.pending.length := by
  cases a with
  | insertionTick =>
    cases hp : s.pending with
    | nil => simp [ErrataRebuild.step, hp]
    | cons x xs => simp [ErrataRebuild.step, hp]
  | erase i => simp [ErrataRebuild.step]
  | idle => simp [ErrataRebuild.step]

/-- Count of deletions is bounded by the number of points. -/
theorem count_le (pts : List Point) (s : ErrataRebuild.State) (a : ErrataRebuild.Action) :
    ((ErrataRebuild.target s a).elim 0 (fun id => (pointIDs pts id).length)) ≤ pts.length := by
  cases h : ErrataRebuild.target s a with
  | none => simp
  | some id => simpa using pointIDs_length_le pts id

/-! ### `PointTrace` builder -/

theorem run_add2 {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (c : Config w) (m n : ℕ) :
    run P ω c (m + n) = run P ω (run P ω c m) n := by
  rw [Nat.add_comm]
  exact DynApproxIdx.Main.MachineLemmas.run_add_glue P ω c n m

theorem pointTrace_nil {w : ℕ} {P : Program} {ω : ℕ → BitVec w} {s : Config w}
    {b : Block} {pts : List Point} {S : Set ℕ} (hs : rangeState s b pts S) (cost : ℕ) :
    PointTrace P ω s b pts S [] cost := by
  refine ⟨fun _ => 0, rfl, fun j hj => absurd hj (by simp), ?_⟩
  intro j hj
  have : j = 0 := by simpa using hj
  subst this
  exact ⟨Nat.zero_le _, by simpa [run] using hs⟩

/-- Prepend one operation: first run `c1 > 0` steps to a state representing `op.apply S`. -/
theorem pointTrace_cons {w : ℕ} {P : Program} {ω : ℕ → BitVec w} {s z : Config w}
    {b : Block} {pts : List Point} {S : Set ℕ} {op : RROp} {ops : List RROp} {cost c1 : ℕ}
    (hs : rangeState s b pts S) (hc1 : 0 < c1) (hz : run P ω s c1 = z)
    (hrest : PointTrace P ω z b pts (op.apply S) ops cost) :
    PointTrace P ω s b pts S (op :: ops) (c1 + cost) := by
  obtain ⟨cuts, h0, hinc, hall⟩ := hrest
  refine ⟨fun j => if j = 0 then 0 else c1 + cuts (j - 1), by simp, ?_, ?_⟩
  · intro j hj
    rcases j with _ | k
    · first | (simp [h0]; omega) | simp [h0, hc1]
    · simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      have := hinc k (by simpa using hj)
      omega
  · intro j hj
    rcases j with _ | k
    · exact ⟨by simp, by simpa [run] using hs⟩
    · simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      obtain ⟨hle, hr⟩ := hall k (by simpa using hj)
      refine ⟨by omega, ?_⟩
      rw [run_add2, hz]
      simpa [List.take_succ_cons] using hr

end DynApproxIdx.Main.SchedT34
namespace DynApproxIdx.Main.SchedT34
open DynBrooks NativeDyadicScheduler SchedLib MachineLemmas
open RangeTree.RAM (State Prim Block put view)
open PairedStaticRectangles (Point)

def PointsSpec (code : Block) (C : ℕ) : Prop :=
  ∀ {w A V fuel id : ℕ} {b : Key} {ps : List ℕ} {L : Locs} {pts : List Point} {S : Set ℕ}
    (s : State w),
    8 ≤ w → addressFits w (slot b) A → 8 < A →
    (∀ j < V, j < A ∧ Nat.pair 1 j < A) → RangeTree.RAM.eraseProgram.length+1 < 2^w →
    (s.mem 0).toNat = slot b → (s.mem 1).toNat = 0 → (s.mem 2).toNat = id →
    (s.mem 3).toNat = ps.length → 2*(L.length+ps.length*fuel)+1 < A →
    owner (host s) b → payloadLog (host s) b L → rangeState (host s) b pts S →
    (∀ j ≥ V, data (host s) (slot b) j = 0) → S ⊆ {j | j < pts.length} →
    RRValidFrom S (ps.map RROp.del) →
    (∀ j p, ps[j]? = some p → Nat.pair id j < A ∧ word (host s) (slot b) 4 (Nat.pair id j)=p) →
    EraseKernel w fuel V pts →
    ∃ n ≤ C*(1+ps.length*(fuel+1)), ∃ t, SExec w (slot b) code s n t ∧
      owner (host t) b ∧ rangeState (host t) b pts ((ps.map RROp.del).foldl (fun S op => op.apply S) S) ∧
      (∃ M, payloadLog (host t) b M ∧ M.take L.length = L ∧ M.length ≤ L.length+ps.length*fuel) ∧
      (∀ r, r ≠ 7 → t.mem (addr (slot b) 0 r) = s.mem (addr (slot b) 0 r)) ∧
      (∀ f j, 2 ≤ f → f ≤ 5 → t.mem (addr (slot b) f j) = s.mem (addr (slot b) f j)) ∧
      ∀ (P : Program) (ω : ℕ → BitVec w) (c : Config w) (pc : ℕ),
        RangeTree.RAM.At P pc (code.code pc) → c.pc = pc → view c = s →
        PointTrace P ω c b pts S (ps.map RROp.del) n

end DynApproxIdx.Main.SchedT34
namespace DynApproxIdx.Main.SchedT34
open DynBrooks NativeDyadicScheduler SchedLib
open PairedStaticRectangles (Point pointIDs pointOpLog livePoints)
open RangeTree.RAM (view State)
set_option maxHeartbeats 1800000

theorem trace_prefix {w : ℕ} {P : Program} {ω : ℕ → BitVec w} {s : Config w}
    {b : Key} {pts : List Point} {S : Set ℕ} {ops : List RROp} {c n : ℕ}
    (init : rangeState s b pts S)
    (p : PointTrace P ω (run P ω s c) b pts S ops n) :
    PointTrace P ω s b pts S ops (c+n) := by
  obtain ⟨cuts,h0,inc,all⟩ := p
  refine ⟨fun j => if j = 0 then 0 else c + cuts j,by simp,?_,?_⟩
  · intro j hj
    have := inc j hj
    have hne : j+1 ≠ 0 := Nat.succ_ne_zero j
    by_cases h : j=0
    · simp only [if_pos h, if_neg hne]
      exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.zero_le _) this) (Nat.le_add_left _ _)
    · simp only [if_neg h, if_neg hne]
      exact Nat.add_lt_add_left this c
  · intro j hj
    by_cases h : j=0
    · subst j; exact ⟨by simp,by simpa [run] using init⟩
    · obtain ⟨le,rep⟩ := all j hj
      simp only [if_neg h,run_add2]
      exact ⟨by omega,rep⟩

theorem sexec_with {w k pc m budget : ℕ} {B : RangeTree.RAM.Block}
    {P : Program} {ω : ℕ → BitVec w} {s : Config w} {t : State w}
    (exe : SExec w k B (view s) m t)
    (atB : RangeTree.RAM.At P pc (B.code pc)) (entry : s.pc=pc)
    (small : m ≤ budget) (post : ℕ → Config w → Prop)
    (done : ∀ z, view z = t → post m z) :
    FragmentRunWith P ω s (pc+B.size) k budget post := by
  obtain ⟨p,v,_,f⟩ := sexec_run exe P ω s pc atB entry rfl
  refine ⟨m,small,p,done _ v,?_,?_⟩
  · intro j hj hc
    obtain ⟨⟨i,hi⟩,_⟩ := hc
    exact ((f j hj.le).2 hj i) hi
  · intro j hj
    exact ⟨(f j hj).1,used_run_of_nonread P ω s m (fun j' hj' i => ((f j' hj'.le).2 hj') i) j hj⟩

theorem queue_after {w : ℕ} {u t : State w} {z : Config w} {b : Key} {h : ℕ} {xs : List ℕ}
    (q : queued (host u) b h xs) (v : view z=t)
    (fr : ∀ i, i ≠ 7 → t.mem (addr (slot b) 0 i) = u.mem (addr (slot b) 0 i))
    (ff : ∀ i, t.mem (addr (slot b) 5 i) = u.mem (addr (slot b) 5 i)) :
    queued z b h xs := by
  have m : z.mem=t.mem := congrArg State.mem v
  simpa only [queued,word,wordsAt,m,fr 4 (by decide),fr 5 (by decide),ff,host] using q

open DelayedDyadicCover (Block replaying phaseStart residentOrdinals)
open ErrataRebuild (Action Invariant)
theorem apply_of_points (points : ∃ code C, PointsSpec code C) :
    ∃ (frag : RangeTree.RAM.Block) (C : ℕ), 0 < C ∧
      ∀ {w pc n head fuel virtualLimit addressBound : ℕ}
        (b : Block) (pts : List Point) (locations : List (ℕ × ℕ)) (state : ErrataRebuild.State)
        (a : Action) (P : Program) (ω : ℕ → BitVec w) (s : Config w),
      w ≥ 8 → b.1 ≠ 0 →
      RangeTree.RAM.eraseProgram.length + 1 < 2^w →
      (match a with
        | .insertionTick => replaying b n
        | .erase id => phaseStart b 2 ≤ n ∧ b.2 ∈ residentOrdinals n b.1 ∧ id ∈ state.reference
        | .idle => False) →
      Invariant state →
      s.pc = pc → RangeTree.RAM.At P pc (frag.code pc) →
      args s [slot b, (editCode a).1, (editCode a).2] →
      owner s b → queued s b head state.pending →
      payloadLog s b locations →
      rangeState s b pts (livePoints pts (state.physical : Set ℕ)) →
      EraseKernel w fuel virtualLimit pts →
      (∀ j ≥ virtualLimit, data s (slot b) j = 0) →
      addressFits w (slot b) addressBound → 8 < addressBound →
      head + state.pending.length < addressBound →
      (∀ j < virtualLimit, j < addressBound ∧ Nat.pair 1 j < addressBound) →
      (∀ id, ErrataRebuild.target state a = some id → id < addressBound ∧ pointList s b pts id ∧
        ∀ j < (pointIDs pts id).length, Nat.pair id j < addressBound) →
      let count := (ErrataRebuild.target state a).elim 0 (fun id => (pointIDs pts id).length)
      let state' := ErrataRebuild.step state a
      let head' := head + (state.pending.length - state'.pending.length)
      let ops := pointOpLog pts state [a]
      2 * (locations.length + count * fuel) + 1 < addressBound →
      FragmentRunWith P ω s (pc + frag.size) (slot b) (C * (1 + count * (fuel+1))) fun cost z =>
        owner z b ∧ queued z b head' state'.pending ∧
        RRValidFrom (livePoints pts (state.physical : Set ℕ)) ops ∧
        PointTrace P ω s b pts (livePoints pts (state.physical : Set ℕ)) ops cost ∧
        rangeState z b pts
          (ops.foldl (fun S op => op.apply S) (livePoints pts (state.physical : Set ℕ))) ∧
        rangeState z b pts (livePoints pts (state'.physical : Set ℕ)) ∧
        (∀ i, i ≠ 4 → i ≠ 5 → i ≠ 7 → z.mem (addr (slot b) 0 i) = s.mem (addr (slot b) 0 i)) ∧
        (∀ f i, 2 ≤ f → f ≤ 4 → z.mem (addr (slot b) f i) = s.mem (addr (slot b) f i)) ∧
        ∃ locations', payloadLog z b locations' ∧ locations'.take locations.length = locations ∧
          locations'.length ≤ locations.length + count * fuel := by
  obtain ⟨B,C,loop⟩ := points
  refine ⟨.seq qMarshal B,166+C,by omega,?_⟩
  intro w pc n h fuel V A b pts L st a P ω s hw _ wide act inv entry atB arg own queue log range kernel tail fit big size vl point count st' head' ops space
  have allow : Allowed st a := by
    cases a with
    | insertionTick => trivial
    | erase => exact act.2.2
    | idle => exact act
  have active : a ≠ .idle := by intro eq;subst a;exact act
  let ps := (ErrataRebuild.target st a).elim [] (pointIDs pts)
  have len : ps.length = count := by
    unfold ps count;cases ErrataRebuild.target st a <;> rfl
  have opl : ps.map RROp.del = ops := by
    unfold ps ops
    cases ht : ErrataRebuild.target st a <;> simp [pointOpLog,ht]
  have valid := opLog_valid pts inv allow
  obtain ⟨u,m,eu,hm,k,z,idx,cnt,ou,qu,lu,ru,tu,ids,fr⟩ :=
    qMarshalSpec (st:=st) (a:=a) hw s active arg fit big queue size point own log range tail
  obtain ⟨l,hl,t,et,ot,rt,⟨M,lm,pre,ml⟩,hdr,fields,trace⟩ := loop (ps:=ps) u hw fit big vl wide k z idx cnt
    (by rw [len];exact space) ou lu ru tu (livePoints_subset _ _) (by rw [opl];exact valid) ids kernel
  rw [len] at hl ml
  rw [opl] at rt trace
  have joined := SExec.seq eu et
  have small : m+l ≤ (166+C)*(1+count*(fuel+1)) := by
    rw [Nat.add_mul];omega
  have hAt := atB
  rw [RangeTree.RAM.Block.code] at hAt
  have atQ : RangeTree.RAM.At P pc (qMarshal.code pc) := rat_left hAt
  have atL : RangeTree.RAM.At P (pc+qMarshal.size) (B.code (pc+qMarshal.size)) := by
    have e := rat_right hAt
    rwa [code_length] at e
  obtain ⟨pcu,vu,_,_⟩ := sexec_run eu P ω s pc atQ entry rfl
  have tr := trace_prefix range (trace P ω _ _ atL pcu vu)
  refine sexec_with (ω:=ω) joined atB entry small _ ?_
  intro y vy
  have mem : y.mem=t.mem := congrArg State.mem vy
  have ry : rangeState y b pts (ops.foldl (fun U op => op.apply U) (livePoints pts (st.physical : Set ℕ))) := by
    simpa only [rangeState,RangeTree.Represents,data,mem,host] using rt
  have ly : payloadLog y b M := by simpa only [payloadLog,word,host,mem] using lm
  refine ⟨?_,queue_after qu vy hdr (fun i => fields 5 i (by decide) (by decide)),valid,tr,ry,?_,?_,?_,
    ⟨M,ly,pre,ml⟩⟩
  · simpa only [owner,word,host,mem] using ot
  · unfold ops at ry; rw [opLog_apply pts st allow] at ry;exact ry
  · intro i ne _ ne7
    rw [mem,hdr i ne7,fr _ (addr_ge ..) (by intro eq; rw [addr_eq_iff] at eq;omega)]
  · intro f i lo hi
    rw [mem,fields f i lo (by omega),fr _ (addr_ge ..) (by intro eq;rw [addr_eq_iff] at eq;omega)]

end DynApproxIdx.Main.SchedT34
namespace DynApproxIdx.Main.SchedT34
open DynBrooks NativeDyadicScheduler SchedLib MachineLemmas
open RangeTree.RAM (State Prim Block put view)
open PairedStaticRectangles (Point)
variable {w k : ℕ}
set_option maxHeartbeats 1600000

def countTest := pb [.sub 4 1 3,.div 4 4 4,.sub 5 5 5,.sub 4 5 4]
def nextCount := Block.seq (pb [.one 4,.add 1 1 4]) countTest

private theorem ct_spec (s : State w) (hw : 8 ≤ w) :
    ∃ t, SExec w k countTest s 4 t ∧ (∀ i, i < 4 ∨ 128 ≤ i → t.mem i=s.mem i) ∧
      (t.mem 4).msb = decide ((s.mem 1).toNat ≠ (s.mem 3).toNat) := by
  refine ⟨_,sexec_pb k [.sub 4 1 3,.div 4 4 4,.sub 5 5 5,.sub 4 5 4] s
    ⟨by simp [PrimSafe],by simp [PrimSafe],by simp [PrimSafe],by simp [PrimSafe],trivial⟩,?_,?_⟩
  · intro i hi
    simp [PRun,stP,Prim.instr,memStep,Function.update_apply,show i ≠ 4 by omega,show i ≠ 5 by omega]
  · simp only [PRun,stP,Prim.instr,memStep,Function.update_apply,if_true,
      if_neg (show (4:ℕ) ≠ 5 by decide),if_neg (show (5:ℕ) ≠ 4 by decide),BitVec.sub_self,BitVec.zero_sub]
    exact positive_if_diff hw _ _

private theorem nc_spec (s : State w) (hw : 8 ≤ w) (lt : (s.mem 1).toNat < (s.mem 3).toNat) :
    ∃ t, SExec w k nextCount s 6 t ∧ (∀ i, i < 4 ∨ 128 ≤ i → i ≠ 1 → t.mem i=s.mem i) ∧
      (t.mem 1).toNat=(s.mem 1).toNat+1 ∧ (t.mem 4).msb = decide ((s.mem 1).toNat+1 ≠ (s.mem 3).toNat) := by
  have e := sexec_pb k [.one 4,.add 1 1 4] s ⟨by simp [PrimSafe],by simp [PrimSafe],trivial⟩
  let u := PRun [.one 4,.add 1 1 4] s
  have f (i : ℕ) (hi : i < 4 ∨ 128 ≤ i) (ne : i ≠ 1) : u.mem i=s.mem i := by
    simp [u,PRun,stP,Prim.instr,memStep,Function.update_apply,show i ≠ 4 by omega,ne]
  have v : (u.mem 1).toNat = (s.mem 1).toNat+1 := by
    have one := toNat_one (one_lt_pow_of_ge8 hw)
    have lim := (s.mem 3).isLt
    simp only [u,PRun,stP,Prim.instr,memStep,Function.update_apply,if_true,if_neg (show (1:ℕ) ≠ 4 by decide)]
    rw [toNat_add_of_lt _ _ (by omega),one]
  obtain ⟨t,et,ft,test⟩ := ct_spec (k:=k) u hw
  rw [v,f 3 (by decide) (by decide)] at test
  exact ⟨t,.seq e et,fun i hi ne => (ft i hi).trans (f i hi ne),by rw [ft 1 (by decide),v],test⟩

def PointPath (b : Key) (pts : List Point) (S : Set ℕ) (ps : List ℕ)
    (s : State w) (x : Block) (n : ℕ) :=
  ∀ (P : Program) (ω : ℕ → BitVec w) (c : Config w) (pc : ℕ),
    RangeTree.RAM.At P pc (x.code pc) → c.pc = pc → view c = s →
    PointTrace P ω c b pts S (ps.map RROp.del) n

private theorem path_step {r m n : ℕ} {x : Block} {s u : State w} {b : Key} {pts : List Point}
    {S : Set ℕ} {p : ℕ} {ps : List ℕ}
    (range : rangeState (host s) b pts S)
    (test : (s.mem r).msb = true) (body : SExec w (slot b) x s m u)
    (path : PointPath b pts ((RROp.del p).apply S) ps u (.loop r x) n) :
    PointPath b pts S (p::ps) s (.loop r x) (1+m+1+n) := by
  intro P ω c pc hAt0 hpc hv
  subst s
  have hAt : RangeTree.RAM.At P pc (Instr.bltz r (pc+2) ::
      Instr.jmp (pc+(3+x.size)) :: (x.code (pc+2) ++ [Instr.jmp pc])) := hAt0
  have hget : P[c.pc]? = some (Instr.bltz r (pc+2)) := by rw [hpc];exact rat_head hAt
  have h2 := rat_tail (rat_tail hAt)
  rw [show pc+1+1 = pc+2 by omega] at h2
  have hback : P[pc + 2 + x.size]? = some (Instr.jmp pc) := by
    simpa [SchedLib.code_length] using rat_head (rat_right h2)
  have hstep : step P ω c = { c with pc := pc + 2 } := step_bltz_true P ω c hget test
  obtain ⟨p1,v1,_⟩ := sexec_run body P ω { c with pc := pc+2 } (pc+2) (rat_left h2) rfl rfl
  have hjpc : P[(run P ω { c with pc := pc+2 } m).pc]? = some (Instr.jmp pc) := by rw [p1]; exact hback
  have hjstep := step_jmp P ω _ hjpc
  rw [List.map_cons]
  apply pointTrace_cons (s:=c) (c1:=1+m+1) (z:={run P ω {c with pc:=pc+2} m with pc:=pc}) range (by omega)
  · rw [run_succ_right,run_one_then,hstep,hjstep]
  · exact path P ω _ pc hAt0 rfl v1
end DynApproxIdx.Main.SchedT34
namespace DynApproxIdx.Main.SchedT34
open DynBrooks NativeDyadicScheduler SchedLib MachineLemmas
open RangeTree.RAM (State Prim Block put view)
open PairedStaticRectangles (Point)
variable {w K logC : ℕ} {b : Key} {body logB : Block}
set_option maxHeartbeats 3600000

def eachPoint (logger body : Block) := Block.seq qOrdinal (.seq (erasePoint logger body) nextCount)
def manyPoints (logger body : Block) := Block.loop 4 (eachPoint logger body)

private def ManyPost (s t : State w) (b : Key) (pts : List Point) (S : Set ℕ)
    (ps : List ℕ) (L : Locs) (fuel : ℕ) :=
  owner (host t) b ∧ rangeState (host t) b pts ((ps.map RROp.del).foldl (fun S op => op.apply S) S) ∧
  (∃ M, payloadLog (host t) b M ∧ M.take L.length = L ∧ M.length ≤ L.length+ps.length*fuel) ∧
  (∀ r, r ≠ 7 → t.mem (addr (slot b) 0 r) = s.mem (addr (slot b) 0 r)) ∧
  ∀ f j, 2 ≤ f → f ≤ 5 → t.mem (addr (slot b) f j) = s.mem (addr (slot b) f j)

private theorem many_spec (tick : EraseBody ep body K) (lg : EntryLog logB logC)
    {A V fuel id : ℕ} {pts : List Point}
    (hw : 8 ≤ w) (fit : addressFits w (slot b) A)
    (ha : 8 < A) (vl : ∀ j < V, j < A ∧ Nat.pair 1 j < A) (lim : ep.length+1 < 2^w)
    (kernel : EraseKernel w fuel V pts)
    (ps : List ℕ) (off : ℕ) (s : State w) (S : Set ℕ) (L : Locs)
    (key : (s.mem 0).toNat = slot b) (ix : (s.mem 1).toNat = off)
    (tag : (s.mem 2).toNat = id) (cnt : (s.mem 3).toNat = off+ps.length)
    (test : (s.mem 4).msb = decide (off ≠ off+ps.length))
    (space : 2*(L.length+ps.length*fuel)+1 < A)
    (own : owner (host s) b) (log : payloadLog (host s) b L)
    (range : rangeState (host s) b pts S) (zero : ∀ j ≥ V, data (host s) (slot b) j = 0)
    (sub : S ⊆ {j | j < pts.length}) (valid : RRValidFrom S (ps.map RROp.del))
    (ord : ∀ j p, ps[j]? = some p → Nat.pair id (off+j) < A ∧
      word (host s) (slot b) 4 (Nat.pair id (off+j))=p) :
    ∃ n ≤ ps.length*(pointC logC K * (fuel+1)+53)+2, ∃ t,
      SExec w (slot b) (manyPoints logB body) s n t ∧ ManyPost s t b pts S ps L fuel ∧
      PointPath b pts S ps s (manyPoints logB body) n := by
  induction ps generalizing off s S L with
  | nil =>
    refine ⟨2,by simp,s,.stop (by simpa using test),⟨own,range,⟨L,log,by simp,by simp⟩,
      fun _ _ => rfl,fun _ _ _ _ => rfl⟩,?_⟩
    intro P ω c pc atc hpc hv
    subst s
    exact pointTrace_nil (s:=c) range _
  | cons p ps ih =>
    rw [List.length_cons,Nat.succ_mul ps.length fuel] at space
    rw [List.length_cons] at cnt test
    rw [List.map_cons,RRValidFrom] at valid
    have mem : p ∈ S := valid.1
    obtain ⟨pa,va⟩ := ord 0 p rfl
    obtain ⟨u,m,eu,hm,pu,fu⟩ := qOrdinal_run hw s key ix tag (fit 4 (by decide) _ pa) va
    have same (f i : ℕ) : (host u).mem (addr (slot b) f i) = (host s).mem (addr (slot b) f i) :=
      fu _ (.inr (addr_ge ..))
    have d : data (host u) (slot b) = data (host s) (slot b) := funext fun i => same 1 i
    have ru : rangeState (host u) b pts S := by unfold rangeState;rw [d];exact range
    have ou : owner (host u) b := by unfold owner word;rw [same];exact own
    obtain ⟨n,hn,v,ev,⟨ov,rv,zv,⟨M,mv,pre,len⟩,reg,hdr,fields⟩,pos⟩ :=
      erase_point_spec tick lg hw fit ha vl lim (by rw [fu 0 (by decide),key]) (by omega)
        ou (pl_change same log) ru (by rw [d]; exact zero) sub mem pu kernel
    have vreg (i : ℕ) (hi : i < 4) : v.mem i = s.mem i := (reg i hi).trans (fu i (.inl hi))
    have one : (v.mem 1).toNat = off := by rw [vreg 1 (by decide),ix]
    have count : (v.mem 3).toNat = off+(ps.length+1) := by rw [vreg 3 (by decide),cnt]
    obtain ⟨z,ez,fz,iz,tz⟩ := nc_spec (k:=slot b) v hw (by omega)
    have samez (f i : ℕ) : (host z).mem (addr (slot b) f i) = (host v).mem (addr (slot b) f i) :=
      fz _ (.inr (addr_ge ..)) (by have := addr_ge (slot b) f i;omega)
    have dz : data (host z) (slot b) = data (host v) (slot b) := funext fun i => samez 1 i
    have rz : rangeState (host z) b pts ((RROp.del p).apply S) := by unfold rangeState;rw [dz];exact rv
    have oz : owner (host z) b := by unfold owner word;rw [samez];exact ov
    have zreg (i : ℕ) (hi : i < 4) (ne : i ≠ 1) : z.mem i = s.mem i :=
      (fz i (.inl hi) ne).trans (vreg i hi)
    have zs (f j : ℕ) (lo : 2 ≤ f) (up : f ≤ 5) :
        z.mem (addr (slot b) f j) = s.mem (addr (slot b) f j) :=
      (samez f j).trans ((fields f j lo up).trans (same f j))
    have zord (i x : ℕ) (hx : ps[i]? = some x) :
        Nat.pair id (off+1+i)<A ∧ word (host z) (slot b) 4 (Nat.pair id (off+1+i))=x := by
      have h := ord (i+1) x (by simpa using hx)
      rw [show off+1+i = off+(i+1) by omega]
      exact ⟨h.1, (congrArg BitVec.toNat (zs 4 _ (by decide) (by decide))).trans h.2⟩
    have eq : off+(ps.length+1) = off+1+ps.length := by omega
    rw [one,count,eq] at tz
    obtain ⟨c,hc,t,et,⟨ot,rt,⟨N,nt,pr',len'⟩,hdt,fdt⟩,path⟩ :=
      ih (off+1) z ((RROp.del p).apply S) M
        (by rw [zreg 0 (by decide) (by decide),key]) (by rw [iz,one])
        (by rw [zreg 2 (by decide) (by decide),tag]) (by rw [zreg 3 (by decide) (by decide),cnt,eq])
        tz (by omega) oz (pl_change samez mv) rz (by rw [dz];exact zv)
        (fun _ h => sub h.1) valid.2 zord
    have go : (s.mem 4).msb = true := by rw [test];exact decide_eq_true (by omega)
    have bodyExec : SExec w (slot b) (eachPoint logB body) s (m+(n+6)) z :=
      .seq eu (.seq ev ez)
    refine ⟨1+(m+(n+6))+1+c,?_,t,.more go bodyExec et,
      ⟨ot,rt,⟨N,nt,log_trans pre pr',?_⟩,?_,?_⟩,path_step range go bodyExec path⟩
    · rw [List.length_cons,Nat.succ_mul];omega
    · rw [List.length_cons,Nat.succ_mul];omega
    · intro r hr;exact (hdt r hr).trans ((samez 0 r).trans ((hdr r hr).trans (same 0 r)))
    · intro f j lo up;exact (fdt f j lo up).trans (zs f j lo up)
end DynApproxIdx.Main.SchedT34
namespace DynApproxIdx.Main.SchedT34
open DynBrooks NativeDyadicScheduler SchedLib MachineLemmas
open RangeTree.RAM (State Prim Block put view)
open PairedStaticRectangles (Point)
set_option maxHeartbeats 2500000

theorem points_of_erase {body logger : Block} {K C : ℕ}
    (tick : EraseBody ep body K) (lg : EntryLog logger C) :
    ∃ code c, PointsSpec code c := by
  refine ⟨.seq countTest (manyPoints logger body),pointC C K + 59,?_⟩
  intro w A V fuel id b ps L pts S s hw fit ha vl lim key ix tag cnt space own log range zero sub valid ord kernel
  obtain ⟨u,e,f,test⟩ := ct_spec (k:=slot b) s hw
  have same (a i : ℕ) : (host u).mem (addr (slot b) a i) = (host s).mem (addr (slot b) a i) :=
    f _ (.inr (addr_ge ..))
  have d : data (host u) (slot b) = data (host s) (slot b) := funext (fun i => same 1 i)
  have ru : rangeState (host u) b pts S := by unfold rangeState;rw [d];exact range
  have ou : owner (host u) b := by unfold owner word;rw [same];exact own
  have uord (i x : ℕ) (hx : ps[i]? = some x) :
      Nat.pair id (0+i)<A ∧ word (host u) (slot b) 4 (Nat.pair id (0+i))=x := by
    rw [Nat.zero_add]
    exact ⟨(ord i x hx).1,(congrArg BitVec.toNat (same 4 _)).trans (ord i x hx).2⟩
  rw [ix,cnt] at test
  obtain ⟨n,hn,t,et,⟨ot,rt,pl,hdr,fields⟩,path⟩ :=
    many_spec tick lg hw fit ha vl lim kernel ps 0 u S L
      (by rw [f 0 (by decide),key]) (by rw [f 1 (by decide),ix])
      (by rw [f 2 (by decide),tag]) (by rw [f 3 (by decide),cnt,Nat.zero_add])
      (by rw [Nat.zero_add];exact test) space ou (pl_change same log) ru (by rw [d];exact zero) sub valid uord
  refine ⟨4+n,?_,t,.seq e et,ot,rt,pl,
    fun r h => (hdr r h).trans (same 0 r),
    fun a i l h => (fields a i l h).trans (same a i),?_⟩
  · have le := Nat.mul_le_mul_left ps.length
      (show pointC C K * (fuel+1)+53 ≤ (pointC C K+59)*(fuel+1) by rw [Nat.add_mul  _ 59];omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (pointC C K+59) ps.length]
    omega
  · intro P ω c pc atc hpc hv
    have code : RangeTree.RAM.At P pc (countTest.code pc ++ (manyPoints logger body).code (pc+countTest.size)) := atc
    have rest := rat_right code
    rw [SchedLib.code_length] at rest
    obtain ⟨pc',v',_⟩ := sexec_run e P ω c pc (rat_left code) hpc hv
    have init : rangeState c b pts S := by
      have mem := mem_of_view hv
      simpa only [rangeState,RangeTree.Represents,data,mem,host] using range
    exact trace_prefix init (path P ω _ _ rest pc' v')
end DynApproxIdx.Main.SchedT34

namespace DynApproxIdx.Main.SchedT34
theorem readyPoints : ∃ code C, PointsSpec code C := by
  obtain ⟨body,K,tick⟩ := erase_body_exists
  have log : EntryLog logB logC := by
    intro w s b L j A hw key fit ha hj hp hl pl idx
    obtain ⟨n,hn,t,e,l,i,o,r,f,v⟩ := log_spec s hw key fit ha hj hp hl pl idx
    exact ⟨n,hn,t,e,l,i,o,fun x h => r x (.inl h),f,v⟩
  exact points_of_erase tick log
end DynApproxIdx.Main.SchedT34

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeDyadicScheduler
open DynApproxIdx.Main.DelayedDyadicCover (Block building replaying phaseSlots startRank phaseStart residentOrdinals cover)
open DynApproxIdx.Main.ErrataRebuild (Action Invariant target)
open DynApproxIdx.Main.PairedStaticRectangles (Point livePoints pointIDs pointOpLog)

theorem solution :
    ∃ (frag : RangeTree.RAM.Block) (C : ℕ), 0 < C ∧
      ∀ {w pc n head fuel virtualLimit addressBound : ℕ}
        (b : Block) (pts : List Point) (locations : List (ℕ × ℕ)) (state : ErrataRebuild.State)
        (a : Action) (P : Program) (ω : ℕ → BitVec w) (s : Config w),
      w ≥ 8 → b.1 ≠ 0 →
      RangeTree.RAM.eraseProgram.length + 1 < 2^w →
      (match a with
        | .insertionTick => replaying b n
        | .erase id => phaseStart b 2 ≤ n ∧ b.2 ∈ residentOrdinals n b.1 ∧ id ∈ state.reference
        | .idle => False) →
      Invariant state →
      s.pc = pc → RangeTree.RAM.At P pc (frag.code pc) →
      args s [slot b, (editCode a).1, (editCode a).2] →
      owner s b → queued s b head state.pending →
      payloadLog s b locations →
      rangeState s b pts (livePoints pts (state.physical : Set ℕ)) →
      EraseKernel w fuel virtualLimit pts →
      (∀ j ≥ virtualLimit, data s (slot b) j = 0) →
      addressFits w (slot b) addressBound → 8 < addressBound →
      head + state.pending.length < addressBound →
      (∀ j < virtualLimit, j < addressBound ∧ Nat.pair 1 j < addressBound) →
      (∀ id, target state a = some id → id < addressBound ∧ pointList s b pts id ∧
        ∀ j < (pointIDs pts id).length, Nat.pair id j < addressBound) →
      let count := (target state a).elim 0 (fun id => (pointIDs pts id).length)
      let state' := ErrataRebuild.step state a
      let head' := head + (state.pending.length - state'.pending.length)
      let ops := pointOpLog pts state [a]
      2 * (locations.length + count * fuel) + 1 < addressBound →
      FragmentRunWith P ω s (pc + frag.size) (slot b) (C * (1 + count * (fuel+1))) fun cost z =>
        owner z b ∧ queued z b head' state'.pending ∧
        RRValidFrom (livePoints pts (state.physical : Set ℕ)) ops ∧
        PointTrace P ω s b pts (livePoints pts (state.physical : Set ℕ)) ops cost ∧
        rangeState z b pts
          (ops.foldl (fun S op => op.apply S) (livePoints pts (state.physical : Set ℕ))) ∧
        rangeState z b pts (livePoints pts (state'.physical : Set ℕ)) ∧
        (∀ i, i ≠ 4 → i ≠ 5 → i ≠ 7 → z.mem (addr (slot b) 0 i) = s.mem (addr (slot b) 0 i)) ∧
        (∀ f i, 2 ≤ f → f ≤ 4 → z.mem (addr (slot b) f i) = s.mem (addr (slot b) f i)) ∧
        ∃ locations', payloadLog z b locations' ∧ locations'.take locations.length = locations ∧
          locations'.length ≤ locations.length + count * fuel := by
  exact SchedT34.apply_of_points SchedT34.readyPoints

