-- Prove2me | solution 1 for DynApproxIdx.Main.native_link_modular_word_block
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T23:50:30.251142+00:00
-- url     : https://prove2.me/submissions/f82b6841-9ad0-46a4-a469-0112e0fa805d

import Definitions.hex_88.hex_b5.Def_DynApproxIdx_Main_NativeWordBlockExecution

namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

@[simp] theorem length_code (b : Block) (pc : ℕ) : (b.code pc).length = b.size := by
  induction b generalizing pc <;> simp [Block.code, Block.size, *] <;> omega

private theorem At.left {P x y : Program} {pc} (h : At P pc (x ++ y)) : At P pc x := by
  intro i hi
  rw [h i (by simp; omega), List.getElem?_append_left hi]

private theorem At.right {P x y : Program} {pc} (h : At P pc (x ++ y)) : At P (pc+x.length) y := by
  intro i hi
  rw [Nat.add_assoc, h (x.length+i) (by simp [hi]), List.getElem?_append_right (by omega)]
  simp

private theorem At.head {P : Program} {pc op rest} (h : At P pc (op :: rest)) : P[pc]? = some op := by
  simpa using h 0 (by simp)

private theorem At.tail {P : Program} {pc op rest} (h : At P pc (op :: rest)) : At P (pc+1) rest := by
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

private theorem run_add {w} (P : Program) (ω : ℕ → BitVec w) (st : Config w) (t u : ℕ) :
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

private theorem Exec.sound {w} {b : Block} {s t : State w} {n} (h : Exec b s n t) :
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


private def Inside {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (lo hi : ℕ) (s : Config w) (n : ℕ) :=
  ∀ j, j<n → lo ≤ (run P ω s j).pc ∧ (run P ω s j).pc < hi
private theorem inside_expand {w : ℕ} {P : Program} {ω : ℕ → BitVec w} {lo hi lo' hi' n} {s : Config w}
    (h : Inside P ω lo hi s n) (l : lo' ≤ lo) (r : hi ≤ hi') : Inside P ω lo' hi' s n :=
  fun i hx => ⟨le_trans l (h i hx).1,lt_of_lt_of_le (h i hx).2 r⟩
private theorem inside_cat {w : ℕ} {P : Program} {ω : ℕ → BitVec w} {lo hi m n} {s : Config w}
    (a : Inside P ω lo hi s m) (b : Inside P ω lo hi (run P ω s m) n) : Inside P ω lo hi s (m+n) := by
  intro i hi'
  by_cases left : i < m
  · exact a i left
  · have eq : i=m+(i-m) := by omega
    rw [eq,run_add];exact b (i-m) (by omega)
private theorem inside_one {w : ℕ} {P : Program} {ω : ℕ → BitVec w} {lo hi} {s : Config w}
    (l : lo ≤ s.pc) (r : s.pc < hi) : Inside P ω lo hi s 1 := by
  intro i h
  have z : i=0 := by omega
  subst i;exact ⟨l,r⟩
private theorem bounded_control {w b s t n} (h : @Exec w b s n t) :
    ∀ (P : Program) (ω : ℕ → BitVec w) pc (st : Config w), At P pc (b.code pc) → st.pc=pc → view st=s →
      Inside P ω pc (pc+b.size) st n := by
  induction h with
  | skip => intro P ω pc st ha hpc hv i h;omega
  | @prim op s t ok => intro P ω pc st ha hpc hv;apply inside_one <;> simp [hpc,Block.size]
  | @seq x y s u t m n left right ix iy =>
    intro P ω pc st ha hpc hv
    obtain ⟨p,v⟩ := left.sound P ω pc st ha.left hpc hv
    apply inside_cat
    · exact inside_expand (ix P ω pc st ha.left hpc hv) le_rfl (by simp [Block.size] <;> omega)
    · exact inside_expand (iy P ω (pc+x.size) _ (by simpa using ha.right) p v) (by omega) (by simp [Block.size] <;> omega)
  | @yes r x y s t n test next ih =>
    intro P ω pc st ha hpc hv
    obtain ⟨head,_,_,hx⟩ := branch_parts ha
    have chk : (st.mem r).msb=true := by simpa [←hv,view] using test
    have hs : step P ω st={st with pc:=pc+2+y.size} := by simp [step,hpc,head,chk]
    apply inside_cat (inside_one (le_of_eq hpc.symm) (by simp [hpc,Block.size] <;> omega))
    exact inside_expand (ih P ω _ (step P ω st) hx (by simp [hs]) (by simpa [hs,view] using hv)) (by omega) (by simp [Block.size] <;> omega)
  | @no r x y s t n test next ih =>
    intro P ω pc st ha hpc hv
    obtain ⟨head,hy,ret,_⟩ := branch_parts ha
    have chk : (st.mem r).msb=false := by simpa [←hv,view] using test
    have hs : step P ω st={st with pc:=pc+1} := by simp [step,hpc,head,chk]
    obtain ⟨pn,_⟩ := next.sound P ω _ (step P ω st) hy (by simp [hs]) (by simpa [hs,view] using hv)
    apply inside_cat
    · apply inside_cat (inside_one (le_of_eq hpc.symm) (by simp [hpc,Block.size] <;> omega))
      exact inside_expand (ih P ω _ (step P ω st) hy (by simp [hs]) (by simpa [hs,view] using hv)) (by omega) (by simp [Block.size] <;> omega)
    · rw [run_add];apply inside_one
      · change pc ≤ (run P ω (step P ω st) n).pc;omega
      · change (run P ω (step P ω st) n).pc < _;simp [Block.size] <;> omega
  | @stop r x s test =>
    intro P ω pc st ha hpc hv
    obtain ⟨head,jump,_,_⟩ := loop_parts ha
    have chk : (st.mem r).msb=false := by simpa [←hv,view] using test
    have hs : step P ω st={st with pc:=pc+1} := by simp [step,hpc,head,chk]
    apply inside_cat (m:=1) (n:=1) (inside_one (le_of_eq hpc.symm) (by simp [hpc,Block.size] <;> omega))
    apply inside_one
    · change pc ≤ (step P ω st).pc;rw [hs];simp
    · change (step P ω st).pc < _;rw [hs];simp [Block.size] <;> omega
  | @more r x s u t m n test body rest ib ir =>
    intro P ω pc st ha hpc hv
    obtain ⟨head,_,hx,ret⟩ := loop_parts ha
    have chk : (st.mem r).msb=true := by simpa [←hv,view] using test
    have hs : step P ω st={st with pc:=pc+2} := by simp [step,hpc,head,chk]
    let mid := run P ω (step P ω st) m
    obtain ⟨pn,vn⟩ := body.sound P ω _ (step P ω st) hx (by simp [hs]) (by simpa [hs,view] using hv)
    change mid.pc=_ at pn
    have hj : step P ω mid={mid with pc:=pc} := jump_step (pn ▸ ret)
    apply inside_cat
    · apply inside_cat
      · apply inside_cat (inside_one (le_of_eq hpc.symm) (by simp [hpc,Block.size] <;> omega))
        exact inside_expand (ib P ω _ (step P ω st) hx (by simp [hs]) (by simpa [hs,view] using hv)) (by omega) (by simp [Block.size] <;> omega)
      · rw [run_add];apply inside_one
        · change pc ≤ mid.pc;omega
        · change mid.pc < _;simp [Block.size] <;> omega
    · rw [run_add,run_add]
      exact ir P ω pc (step P ω mid) ha (by simp [hj]) (by simpa [hj,view,mid] using vn)
private theorem no_coin (b : Block) (pc r : ℕ) : Instr.coin r∉b.code pc := by
  induction b generalizing pc with
  | skip => simp [Block.code]
  | prim p => cases p <;> simp [Block.code,Prim.instr]
  | seq a b ia ib => simp [Block.code,ia,ib]
  | branch _ a b ia ib => simp [Block.code,ia,ib]
  | loop _ a ia => simp [Block.code,ia]
set_option maxHeartbeats 1500000 in
private theorem coin_stays {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (s : Config w)
    (n : ∀ r, P[s.pc]?≠some (.coin r)) : (step P ω s).coinPos=s.coinPos := by
  cases h : P[s.pc]? with
  | none => simp [step,h]
  | some op =>
    cases op <;> simp only [step,h]
    all_goals first | rfl | (split <;> rfl) | exact False.elim (n _ h)
private theorem constant_coins {w b s t n} (trace : @Exec w b s n t)
    (P : Program) (ω : ℕ → BitVec w) pc (st : Config w) (code : At P pc (b.code pc)) (entry : st.pc=pc) (v : view st=s) :
    ∀ j ≤ n, (run P ω st j).coinPos=st.coinPos := by
  have inside := bounded_control trace P ω pc st code entry v
  intro j
  induction j with
  | zero => intro _;rfl
  | succ i ih =>
    intro bound
    let current := run P ω st i
    obtain ⟨lo,hi⟩ := inside i (by omega)
    change pc ≤ current.pc at lo;change current.pc < pc+b.size at hi
    have cand := code (current.pc-pc) (by rw [length_code];omega)
    rw [show pc+(current.pc-pc)=current.pc by omega] at cand
    have nc (r : ℕ) (h : P[current.pc]?=some (.coin r)) : False :=
      no_coin b pc r (List.mem_of_getElem? (cand.symm.trans h))
    rw [run_add];change (step P ω current).coinPos=_
    exact (coin_stays P ω current nc).trans (ih (by omega))
private theorem early {w b s t n} (trace : @Exec w b s n t)
    (P : Program) (ω : ℕ → BitVec w) pc (st : Config w) (code : At P pc (b.code pc)) (entry : st.pc=pc) (v : view st=s) :
    ∀ j, j<n → ¬IsCompleted P (run P ω st j) := by
  intro j h done
  let mid := run P ω st j
  obtain ⟨⟨r,fetch⟩,empty⟩ := done
  have fixed : step P ω mid=mid := by change P[mid.pc]?=some (.read r) at fetch;change mid.input=[] at empty;rw [step,fetch,empty]
  have same (i : ℕ) : run P ω mid i=mid := by
    induction i with
    | zero => rfl
    | succ i ih => rw [run_add,ih];exact fixed
  have eq := same (n-j)
  change run P ω (run P ω st j) (n-j)=_ at eq
  rw [←run_add,show j+(n-j)=n by omega] at eq
  have exit := (trace.sound P ω pc st code entry v).1
  have last := (bounded_control trace P ω pc st code entry v j h).2
  rw [eq] at exit;change mid.pc < _ at last;omega
end DynApproxIdx.Main.RangeTree.RAM

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM

theorem solution : NativeWordBlockExecution.Spec := by
  intro w b n s d exec P η pc c installed entry sameView
  obtain ⟨exit,viewed⟩:=exec.sound P η pc c installed entry sameView
  have inside := bounded_control exec P η pc c installed entry sameView
  exact ⟨exit,viewed,fun j small=>⟨(inside j small).1,(inside j small).2,early exec P η pc c installed entry sameView j small⟩,
    constant_coins exec P η pc c installed entry sameView⟩
