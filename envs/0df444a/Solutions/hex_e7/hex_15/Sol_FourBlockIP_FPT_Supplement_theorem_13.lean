-- Prove2me | solution 1 for FourBlockIP.FPT.Supplement.theorem_13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:59:22.395221+00:00
-- url     : https://prove2.me/submissions/9a8cb3bc-5f87-448d-a743-fb4a0cf96dbd

import Mathlib
import Definitions.hex_15.hex_d9.Def_FourBlockIP_FPT_Machine
import Definitions.hex_fa.hex_ac.Def_FourBlockIP_FPT_Supplement_FairMatching
set_option maxHeartbeats 1000000
section
namespace FourBlockIP.FPT.T13
open FourBlockIP.FPT
abbrev Store := ℕ → ℤ
inductive BOp where
  | const (d : ℕ) (v : ℤ)
  | copy (d a : ℕ)
  | add (d a b : ℕ) | sub (d a b : ℕ) | mul (d a b : ℕ)
  | div (d a b : ℕ) | mod (d a b : ℕ)
  | load (d a : ℕ) | store (a s : ℕ)
def BOp.toInstr : BOp → Instr
  | .const d v => .const d v
  | .copy d a => .copy d a
  | .add d a b => .add d a b
  | .sub d a b => .sub d a b
  | .mul d a b => .mul d a b
  | .div d a b => .div d a b
  | .mod d a b => .mod d a b
  | .load d a => .load d a
  | .store a s => .store a s
def BOp.eval : BOp → Store → Store
  | .const d v, σ => Function.update σ d v
  | .copy d a, σ => Function.update σ d (σ a)
  | .add d a b, σ => Function.update σ d (σ a + σ b)
  | .sub d a b, σ => Function.update σ d (σ a - σ b)
  | .mul d a b, σ => Function.update σ d (σ a * σ b)
  | .div d a b, σ => Function.update σ d (σ a / σ b)
  | .mod d a b, σ => Function.update σ d (σ a % σ b)
  | .load d a, σ => Function.update σ d (σ (σ a).toNat)
  | .store a s, σ => Function.update σ (σ a).toNat (σ s)
inductive Stmt where
  | skip
  | op (o : BOp)
  | seq (s t : Stmt)
  | ite (a b : ℕ) (s t : Stmt)
  | loop (a b : ℕ) (s : Stmt)
inductive Exec : Stmt → Store → Store → ℕ → Prop
  | skip (σ) : Exec .skip σ σ 0
  | op (o σ) : Exec (.op o) σ (o.eval σ) 1
  | seq {s t σ σ₁ σ₂ c₁ c₂} : Exec s σ σ₁ c₁ → Exec t σ₁ σ₂ c₂ → Exec (.seq s t) σ σ₂ (c₁ + c₂)
  | iteT {a b s t σ σ' c} : σ a ≤ σ b → Exec s σ σ' c → Exec (.ite a b s t) σ σ' (c + 1)
  | iteF {a b s t σ σ' c} : ¬ σ a ≤ σ b → Exec t σ σ' c → Exec (.ite a b s t) σ σ' (c + 2)
  | loopF {a b s σ} : ¬ σ a ≤ σ b → Exec (.loop a b s) σ σ 2
  | loopT {a b s σ σ₁ σ₂ c₁ c₂} : σ a ≤ σ b → Exec s σ σ₁ c₁ →
      Exec (.loop a b s) σ₁ σ₂ c₂ → Exec (.loop a b s) σ σ₂ (c₁ + c₂ + 2)
def Stmt.len : Stmt → ℕ
  | .skip => 0
  | .op _ => 1
  | .seq s t => s.len + t.len
  | .ite _ _ s t => t.len + s.len + 2
  | .loop _ _ s => s.len + 3
def Stmt.compile : Stmt → ℕ → List Instr
  | .skip, _ => []
  | .op o, _ => [o.toInstr]
  | .seq s t, pc => s.compile pc ++ t.compile (pc + s.len)
  | .ite a b s t, pc =>
      [Instr.jle a b (pc + t.len + 2)] ++ t.compile (pc + 1) ++
        [Instr.jle 0 0 (pc + t.len + s.len + 2)] ++ s.compile (pc + t.len + 2)
  | .loop a b s, pc =>
      [Instr.jle a b (pc + 2), Instr.jle 0 0 (pc + s.len + 3)] ++ s.compile (pc + 2) ++
        [Instr.jle 0 0 pc]
def CodeAt (P : Program) (pc : ℕ) (code : List Instr) : Prop :=
  ∀ i (h : i < code.length), P[pc + i]? = some code[i]
end FourBlockIP.FPT.T13
end
section
namespace FourBlockIP.FPT.T13.H
open FourBlockIP.FPT FourBlockIP.FPT.T13
theorem step_op (P : Program) (O : ComparisonOracle) (st : State) (o : BOp)
    (h : P[st.pc]? = some o.toInstr) :
    step P O st = ⟨st.pc + 1, o.eval st.reg, st.realReg, st.cost + 1⟩ := by
  cases o <;> simp [step, h, BOp.toInstr, BOp.eval, State.writeInt]
theorem step_jle (P : Program) (O : ComparisonOracle) (st : State) (a b t : ℕ)
    (h : P[st.pc]? = some (Instr.jle a b t)) :
    step P O st =
      ⟨if st.reg a ≤ st.reg b then t else st.pc + 1, st.reg, st.realReg, st.cost + 1⟩ := by
  simp [step, h]
theorem len_compile (s : Stmt) (pc : ℕ) : (s.compile pc).length = s.len := by
  induction s generalizing pc with
  | skip => rfl
  | op o => rfl
  | seq s t ihs iht => simp [Stmt.compile, Stmt.len, ihs, iht]
  | ite a b s t ihs iht => simp [Stmt.compile, Stmt.len, ihs, iht]; omega
  | loop a b s ih => simp [Stmt.compile, Stmt.len, ih]
theorem codeAt_append {P : Program} {pc : ℕ} {l₁ l₂ : List Instr}
    (h : CodeAt P pc (l₁ ++ l₂)) : CodeAt P pc l₁ ∧ CodeAt P (pc + l₁.length) l₂ := by
  constructor
  · intro i hi
    have := h i (by simp; omega)
    rw [this, List.getElem_append_left hi]
  · intro i hi
    have := h (l₁.length + i) (by simp; omega)
    rw [← Nat.add_assoc] at this
    rw [this, List.getElem_append_right (by omega)]
    simp
theorem codeAt_single {P : Program} {pc : ℕ} {i : Instr} (h : CodeAt P pc [i]) :
    P[pc]? = some i := by
  have := h 0 (by simp)
  simpa using this
theorem iter_add (P : Program) (O : ComparisonOracle) (a b : ℕ) (st : State) :
    (step P O)^[a + b] st = (step P O)^[b] ((step P O)^[a] st) := by
  rw [Nat.add_comm, Function.iterate_add_apply]
theorem compile_correct (P : Program) (O : ComparisonOracle) {s : Stmt} {σ σ' : Store} {c : ℕ}
    (h : Exec s σ σ' c) (pc : ℕ) (hP : CodeAt P pc (s.compile pc)) (st : State)
    (hpc : st.pc = pc) (hreg : st.reg = σ) :
    ∃ n : ℕ, (step P O)^[n] st =
      { pc := pc + s.len, reg := σ', realReg := st.realReg, cost := st.cost + c } := by
  induction h generalizing pc st with
  | skip σ =>
    refine ⟨0, ?_⟩
    cases st; simp_all [Stmt.len]
  | op o σ =>
    refine ⟨1, ?_⟩
    have h1 : P[st.pc]? = some o.toInstr := by
      rw [hpc]; exact codeAt_single hP
    simp only [Function.iterate_one]
    rw [step_op P O st o h1, hpc, hreg]; rfl
  | @seq s t σ σ₁ σ₂ c₁ c₂ _ _ ihs iht =>
    simp only [Stmt.compile] at hP
    obtain ⟨h1, h2⟩ := codeAt_append hP
    rw [len_compile] at h2
    obtain ⟨n₁, hn₁⟩ := ihs pc h1 st hpc hreg
    obtain ⟨n₂, hn₂⟩ := iht (pc + s.len) h2 ⟨pc + s.len, σ₁, st.realReg, st.cost + c₁⟩ rfl rfl
    refine ⟨n₁ + n₂, ?_⟩
    rw [iter_add, hn₁, hn₂]
    simp [Stmt.len, Nat.add_assoc]
  | @iteT a b s t σ σ' c hab _ ih =>
    simp only [Stmt.compile] at hP
    obtain ⟨h1, h2⟩ := codeAt_append hP
    obtain ⟨h1, _⟩ := codeAt_append h1
    obtain ⟨h1, _⟩ := codeAt_append h1
    simp only [List.length_append, List.length_cons, List.length_nil, len_compile] at h2
    have hj : P[st.pc]? = some (Instr.jle a b (pc + t.len + 2)) := by
      rw [hpc]; exact codeAt_single h1
    have hs := step_jle P O st a b _ hj
    rw [hreg, if_pos hab] at hs
    have e : pc + (0 + 1 + t.len + (0 + 1)) = pc + t.len + 2 := by omega
    rw [e] at h2
    obtain ⟨n, hn⟩ := ih (pc + t.len + 2) h2 ⟨pc + t.len + 2, σ, st.realReg, st.cost + 1⟩ rfl rfl
    refine ⟨1 + n, ?_⟩
    rw [iter_add, Function.iterate_one, hs, hn]
    simp only [Stmt.len, State.mk.injEq]
    refine ⟨by omega, trivial, trivial, by omega⟩
  | @iteF a b s t σ σ' c hab _ ih =>
    simp only [Stmt.compile] at hP
    obtain ⟨h1, _⟩ := codeAt_append hP
    obtain ⟨h1, h3⟩ := codeAt_append h1
    obtain ⟨h1, h2⟩ := codeAt_append h1
    simp only [List.length_append, List.length_cons, List.length_nil, len_compile] at h2 h3
    have hj : P[st.pc]? = some (Instr.jle a b (pc + t.len + 2)) := by
      rw [hpc]; exact codeAt_single h1
    have hs := step_jle P O st a b _ hj
    rw [hreg, if_neg hab, hpc] at hs
    obtain ⟨n, hn⟩ := ih (pc + 1) (by simpa using h2) ⟨pc + 1, σ, st.realReg, st.cost + 1⟩ rfl rfl
    have hj2 : P[pc + 1 + t.len]? = some (Instr.jle 0 0 (pc + t.len + s.len + 2)) := by
      have := codeAt_single h3; simpa [Nat.add_assoc] using this
    refine ⟨1 + n + 1, ?_⟩
    rw [iter_add, iter_add, Function.iterate_one, hs, hn,
      step_jle P O _ 0 0 _ hj2]
    simp only [le_refl, if_true, Stmt.len, State.mk.injEq]
    refine ⟨by omega, trivial, trivial, by omega⟩
  | @loopF a b s σ hab =>
    simp only [Stmt.compile] at hP
    obtain ⟨h1, _⟩ := codeAt_append hP
    obtain ⟨h1, _⟩ := codeAt_append h1
    have hj : P[st.pc]? = some (Instr.jle a b (pc + 2)) := by
      have := h1 0 (by simp); rw [hpc]; simpa using this
    have hj2 : P[pc + 1]? = some (Instr.jle 0 0 (pc + s.len + 3)) := by
      have := h1 1 (by simp); simpa using this
    have hs := step_jle P O st a b _ hj
    rw [hreg, if_neg hab, hpc] at hs
    refine ⟨1 + 1, ?_⟩
    rw [iter_add, Function.iterate_one, hs, step_jle P O _ 0 0 _ hj2]
    simp only [le_refl, if_true, Stmt.len, State.mk.injEq, and_true]
    omega
  | @loopT a b s σ σ₁ σ₂ c₁ c₂ hab _ _ ihs ihl =>
    have hP' := hP
    simp only [Stmt.compile] at hP
    obtain ⟨h1, h3⟩ := codeAt_append hP
    obtain ⟨h1, h2⟩ := codeAt_append h1
    simp only [List.length_append, List.length_cons, List.length_nil, len_compile] at h2 h3
    have hj : P[st.pc]? = some (Instr.jle a b (pc + 2)) := by
      have := h1 0 (by simp); rw [hpc]; simpa using this
    have hj3 : P[pc + (2 + s.len)]? = some (Instr.jle 0 0 pc) := codeAt_single h3
    have hs := step_jle P O st a b _ hj
    rw [hreg, if_pos hab] at hs
    obtain ⟨n, hn⟩ := ihs (pc + 2) (by simpa using h2) ⟨pc + 2, σ, st.realReg, st.cost + 1⟩ rfl rfl
    have hj3' : P[pc + 2 + s.len]? = some (Instr.jle 0 0 pc) := by
      rw [Nat.add_assoc]; exact hj3
    obtain ⟨m, hm⟩ := ihl pc hP' ⟨pc, σ₁, st.realReg, st.cost + 1 + c₁ + 1⟩ rfl rfl
    refine ⟨1 + n + 1 + m, ?_⟩
    rw [iter_add, iter_add, iter_add, Function.iterate_one, hs, hn,
      step_jle P O _ 0 0 _ hj3']
    simp only [le_refl, if_true]
    rw [hm]
    simp only [State.mk.injEq]
    refine ⟨trivial, trivial, trivial, by omega⟩
theorem run_eq_iterate (P : Program) (O : ComparisonOracle) (input : List ℤ) (realInput : List ℝ)
    (t : ℕ) : run P O input realInput t = (step P O)^[t] (initState input realInput) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ← ih]; rfl
end FourBlockIP.FPT.T13.H
end
namespace FourBlockIP.FPT.T13
open FourBlockIP.FPT
theorem compile_correct (P : Program) (O : ComparisonOracle) {s : Stmt} {σ σ' : Store} {c : ℕ}
    (h : Exec s σ σ' c) (pc : ℕ) (hP : CodeAt P pc (s.compile pc)) (st : State)
    (hpc : st.pc = pc) (hreg : st.reg = σ) :
    ∃ n : ℕ, (step P O)^[n] st =
      { pc := pc + s.len, reg := σ', realReg := st.realReg, cost := st.cost + c } := by
  exact H.compile_correct P O h pc hP st hpc hreg
theorem run_eq_iterate (P : Program) (O : ComparisonOracle) (input : List ℤ) (realInput : List ℝ)
    (t : ℕ) : run P O input realInput t = (step P O)^[t] (initState input realInput) := H.run_eq_iterate P O input realInput t
end FourBlockIP.FPT.T13
section
namespace FourBlockIP.FPT.T13
open FourBlockIP.FPT.Supplement
variable (I : FairMatchingInstance)
def beta : ℕ := 2 * I.nU + 2
def Zexp : ℕ := I.k * I.nU * (I.nC + 3) + 1
def Bv : ℕ := 2 ^ Zexp I
def Xv (idx : ℕ) : ℕ := Bv I ^ (beta I ^ idx)
def Pv : ℕ := ∏ u : Fin I.nU, ∑ v ∈ Finset.univ.filter (fun v : Fin I.k => I.adj u v = true),
  Xv I (v.val * I.nC + (I.col u).val) * Xv I (I.k * I.nC + v.val)
def Rv : ℕ := ∏ v : Fin I.k,
  ((∑ m ∈ Finset.range (I.nU + 1), ∏ c : Fin I.nC,
      ∑ x ∈ (Finset.range (I.nU + 1)).filter (fun x => m ≤ x ∧ x ≤ m + I.ell),
        Xv I (v.val * I.nC + c.val) ^ (I.nU - x)) *
    ∑ y ∈ (Finset.range (I.nU + 1)).filter (fun y : ℕ => I.qMinus ≤ (y : ℤ) ∧ (y : ℤ) ≤ I.qPlus),
      Xv I (I.k * I.nC + v.val) ^ (I.nU - y))
def BEv : ℕ := ∏ idx ∈ Finset.range (I.k * (I.nC + 1)), Xv I idx ^ I.nU
end FourBlockIP.FPT.T13
end
section
namespace FourBlockIP.FPT.T13.M
open FourBlockIP.FPT.Supplement FourBlockIP.FPT.T13 Finset
theorem geom_low (B E : ℕ) (hB : 1 ≤ B) : ∑ p ∈ range E, (B - 1) * B ^ p + 1 = B ^ E := by
  induction E with
  | zero => simp
  | succ E ih =>
    rw [sum_range_succ, add_right_comm, ih, pow_succ]
    have : B - 1 + 1 = B := by omega
    calc B ^ E + (B - 1) * B ^ E = (B - 1 + 1) * B ^ E := by ring
      _ = B ^ E * B := by rw [this, mul_comm]
theorem extract {α : Type*} (S : Finset α) (e c : α → ℕ) (B E : ℕ) (hB : 1 ≤ B)
    (hc : ∀ p, ∑ j ∈ S.filter (fun j => e j = p), c j < B) :
    (∑ j ∈ S, c j * B ^ e j) / B ^ E % B = ∑ j ∈ S.filter (fun j => e j = E), c j := by
  classical
  set M := ∑ j ∈ S.filter (fun j => e j = E), c j with hM
  set L := ∑ j ∈ S.filter (fun j => e j < E), c j * B ^ e j with hL
  set H := ∑ j ∈ S.filter (fun j => E < e j), c j * B ^ (e j - (E + 1)) with hH
  have hsplit : ∑ j ∈ S, c j * B ^ e j = L + B ^ E * (M + B * H) := by
    have h1 : ∑ j ∈ S, c j * B ^ e j = ∑ j ∈ S.filter (fun j => e j < E), c j * B ^ e j +
        ∑ j ∈ S.filter (fun j => ¬ e j < E), c j * B ^ e j := (sum_filter_add_sum_filter_not _ _ _).symm
    have h2 : ∑ j ∈ S.filter (fun j => ¬ e j < E), c j * B ^ e j =
        ∑ j ∈ (S.filter (fun j => ¬ e j < E)).filter (fun j => e j = E), c j * B ^ e j +
        ∑ j ∈ (S.filter (fun j => ¬ e j < E)).filter (fun j => ¬ e j = E), c j * B ^ e j :=
      (sum_filter_add_sum_filter_not _ _ _).symm
    have h3 : (S.filter (fun j => ¬ e j < E)).filter (fun j => e j = E) = S.filter (fun j => e j = E) := by
      ext j; simp only [mem_filter]; constructor
      · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
      · rintro ⟨a, b⟩; exact ⟨⟨a, by omega⟩, b⟩
    have h4 : (S.filter (fun j => ¬ e j < E)).filter (fun j => ¬ e j = E) = S.filter (fun j => E < e j) := by
      ext j; simp only [mem_filter]; constructor
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, by omega⟩
      · rintro ⟨a, b⟩; exact ⟨⟨a, by omega⟩, by omega⟩
    rw [h1, h2, h3, h4]
    have h5 : ∑ j ∈ S.filter (fun j => e j = E), c j * B ^ e j = B ^ E * M := by
      rw [hM, mul_sum]; apply sum_congr rfl; intro j hj
      rw [(mem_filter.1 hj).2, mul_comm]
    have h6 : ∑ j ∈ S.filter (fun j => E < e j), c j * B ^ e j = B ^ E * (B * H) := by
      rw [hH, mul_sum, mul_sum]; apply sum_congr rfl; intro j hj
      have := (mem_filter.1 hj).2
      have : e j = E + 1 + (e j - (E + 1)) := by omega
      conv_lhs => rw [this]
      rw [pow_add, pow_succ]; ring
    rw [h5, h6]; ring
  have hLlt : L < B ^ E := by
    have hmaps : ∀ j ∈ S.filter (fun j => e j < E), e j ∈ range E := by
      intro j hj; exact mem_range.2 (mem_filter.1 hj).2
    rw [hL, ← sum_fiberwise_of_maps_to hmaps]
    have hle : ∀ p ∈ range E, ∑ j ∈ (S.filter (fun j => e j < E)).filter (fun j => e j = p),
        c j * B ^ e j ≤ (B - 1) * B ^ p := by
      intro p _
      have : ∑ j ∈ (S.filter (fun j => e j < E)).filter (fun j => e j = p), c j * B ^ e j =
          (∑ j ∈ (S.filter (fun j => e j < E)).filter (fun j => e j = p), c j) * B ^ p := by
        rw [sum_mul]; apply sum_congr rfl; intro j hj; rw [(mem_filter.1 hj).2]
      rw [this]
      apply Nat.mul_le_mul_right
      have hsub : (S.filter (fun j => e j < E)).filter (fun j => e j = p) ⊆ S.filter (fun j => e j = p) := by
        intro j hj; simp only [mem_filter] at hj ⊢; exact ⟨hj.1.1, hj.2⟩
      have := sum_le_sum_of_subset (f := c) hsub
      have := hc p
      omega
    have := sum_le_sum hle
    have hg := geom_low B E hB
    omega
  rw [hsplit, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hLlt, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc E)]
theorem digits_eq {ι : Type*} [Fintype ι] (pos : ι → ℕ) (hpos : Function.Injective pos)
    (β : ℕ) (hβ : 1 ≤ β) (d d' : ι → ℕ) (hd : ∀ j, d j < β) (hd' : ∀ j, d' j < β)
    (h : ∑ j, β ^ pos j * d j = ∑ j, β ^ pos j * d' j) : d = d' := by
  classical
  have key : ∀ (f : ι → ℕ), (∀ j, f j < β) → ∀ j0,
      (∑ j, β ^ pos j * f j) / β ^ pos j0 % β = f j0 := by
    intro f hf j0
    have hfil : ∀ p, (univ : Finset ι).filter (fun j => pos j = p) =
        if h : ∃ i, pos i = p then {Classical.choose h} else ∅ := by
      intro p
      split_ifs with h
      · ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro hj; exact hpos (hj.trans (Classical.choose_spec h).symm)
        · intro hj; rw [hj]; exact Classical.choose_spec h
      · ext j; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hj; exact h ⟨j, hj⟩
    have := extract univ pos f β (pos j0) hβ (by
      intro p; rw [hfil p]; split_ifs
      · simp [hf]
      · simp; omega)
    simp_rw [mul_comm (β ^ _)] 
    rw [this, hfil (pos j0), dif_pos ⟨j0, rfl⟩]
    simp only [sum_singleton]
    have : Classical.choose (⟨j0, rfl⟩ : ∃ i, pos i = pos j0) = j0 :=
      hpos (Classical.choose_spec (⟨j0, rfl⟩ : ∃ i, pos i = pos j0))
    rw [this]
  funext j0
  rw [← key d hd j0, ← key d' hd' j0, h]
theorem sum_fiber {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq γ] (f : α → γ) (g : γ → ℕ) :
    ∑ a, g (f a) = ∑ c, (univ.filter (fun a => f a = c)).card * g c := by
  rw [← Finset.sum_fiberwise univ f (fun a => g (f a))]
  apply sum_congr rfl; intro c _
  rw [sum_congr rfl (fun a ha => by rw [(mem_filter.1 ha).2])]
  simp [sum_const]
variable (I : FairMatchingInstance)
abbrev Idx := (Fin I.k × Fin I.nC) ⊕ Fin I.k
def pos : Idx I → ℕ
  | .inl p => p.1.val * I.nC + p.2.val
  | .inr v => I.k * I.nC + v.val
theorem pos_lt (j : Idx I) : pos I j < I.k * (I.nC + 1) := by
  rcases j with ⟨v, c⟩ | v
  · simp only [pos]
    have hv := v.isLt; have hc := c.isLt
    have : (v.val + 1) * I.nC ≤ I.k * I.nC := Nat.mul_le_mul_right _ hv
    nlinarith
  · simp only [pos]; have := v.isLt; nlinarith
theorem pos_inj : Function.Injective (pos I) := by
  have aux : ∀ (v : Fin I.k) (c : Fin I.nC), (v.val * I.nC + c.val) / I.nC = v.val ∧
      (v.val * I.nC + c.val) % I.nC = c.val := by
    intro v c
    have hC : 0 < I.nC := by have := c.isLt; omega
    constructor
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hC, Nat.div_eq_of_lt c.isLt, zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.isLt]
  have hlt : ∀ (v : Fin I.k) (c : Fin I.nC), v.val * I.nC + c.val < I.k * I.nC := by
    intro v c
    have hv := v.isLt; have hc := c.isLt
    have : (v.val + 1) * I.nC ≤ I.k * I.nC := Nat.mul_le_mul_right _ hv
    nlinarith
  rintro (⟨v, c⟩ | v) (⟨v', c'⟩ | v') h <;> simp only [pos] at h
  · obtain ⟨a1, a2⟩ := aux v c; obtain ⟨b1, b2⟩ := aux v' c'
    rw [h] at a1 a2
    have e1 : v = v' := Fin.ext (a1.symm.trans b1)
    have e2 : c = c' := Fin.ext (a2.symm.trans b2)
    rw [e1, e2]
  · have := hlt v c; omega
  · have := hlt v' c'; omega
  · have : v = v' := Fin.ext (by omega)
    rw [this]
theorem sum_pos (f : ℕ → ℕ) : ∑ j : Idx I, f (pos I j) = ∑ i ∈ range (I.k * (I.nC + 1)), f i := by
  classical
  rw [← sum_image (fun a _ b _ h => pos_inj I h)]
  congr 1
  apply eq_of_subset_of_card_le
  · intro i hi; obtain ⟨j, _, rfl⟩ := mem_image.1 hi; exact mem_range.2 (pos_lt I j)
  · rw [card_image_of_injective _ (pos_inj I), card_range, card_univ]
    simp [Fintype.card_sum, Fintype.card_prod]; nlinarith
def kr (d : Idx I → ℕ) : ℕ := ∑ j, beta I ^ pos I j * d j
def LP : Finset (Fin I.nU → Fin I.k) :=
  Fintype.piFinset (fun u => univ.filter (fun v => I.adj u v = true))
def win (mv : ℕ) : Finset ℕ := (range (I.nU + 1)).filter (fun x => mv ≤ x ∧ x ≤ mv + I.ell)
def Yset : Finset ℕ :=
  (range (I.nU + 1)).filter (fun y : ℕ => I.qMinus ≤ (y : ℤ) ∧ (y : ℤ) ≤ I.qPlus)
def Lv : Finset ((Σ _ : ℕ, Fin I.nC → ℕ) × ℕ) :=
  ((range (I.nU + 1)).sigma (fun mv => Fintype.piFinset (fun _ : Fin I.nC => win I mv))) ×ˢ Yset I
def TS : Finset (Fin I.k → (Σ _ : ℕ, Fin I.nC → ℕ) × ℕ) := Fintype.piFinset (fun _ => Lv I)
def eP (m : Fin I.nU → Fin I.k) : ℕ :=
  ∑ u, (beta I ^ pos I (.inl (m u, I.col u)) + beta I ^ pos I (.inr (m u)))
def eLoc (v : Fin I.k) (τ : (Σ _ : ℕ, Fin I.nC → ℕ) × ℕ) : ℕ :=
  ∑ c, beta I ^ pos I (.inl (v, c)) * (I.nU - τ.1.2 c) + beta I ^ pos I (.inr v) * (I.nU - τ.2)
def eR (ts : Fin I.k → (Σ _ : ℕ, Fin I.nC → ℕ) × ℕ) : ℕ := ∑ v, eLoc I v (ts v)
def aD (m : Fin I.nU → Fin I.k) : Idx I → ℕ
  | .inl p => I.colorCount m p.1 p.2
  | .inr v => I.load m v
def bD (ts : Fin I.k → (Σ _ : ℕ, Fin I.nC → ℕ) × ℕ) : Idx I → ℕ
  | .inl p => I.nU - (ts p.1).1.2 p.2
  | .inr v => I.nU - (ts v).2
theorem Pv_eq : Pv I = ∑ m ∈ LP I, Bv I ^ eP I m := by
  unfold Pv LP eP
  rw [prod_univ_sum]
  apply sum_congr rfl; intro m _
  rw [← prod_pow_eq_pow_sum]
  apply prod_congr rfl; intro u _
  simp only [Xv, pos, ← pow_add]
theorem Rfac (v : Fin I.k) :
    ((∑ m ∈ Finset.range (I.nU + 1), ∏ c : Fin I.nC,
      ∑ x ∈ (Finset.range (I.nU + 1)).filter (fun x => m ≤ x ∧ x ≤ m + I.ell),
        Xv I (v.val * I.nC + c.val) ^ (I.nU - x)) *
    ∑ y ∈ (Finset.range (I.nU + 1)).filter (fun y : ℕ => I.qMinus ≤ (y : ℤ) ∧ (y : ℤ) ≤ I.qPlus),
      Xv I (I.k * I.nC + v.val) ^ (I.nU - y)) = ∑ τ ∈ Lv I, Bv I ^ eLoc I v τ := by
  unfold Lv eLoc
  rw [sum_product, sum_sigma, sum_mul]
  apply sum_congr rfl; intro mv _
  rw [prod_univ_sum, sum_mul]
  apply sum_congr rfl; intro xs _
  rw [mul_sum]
  apply sum_congr rfl; intro y _
  simp only [Xv, ← pow_mul, pow_add, prod_pow_eq_pow_sum, pos]
theorem Rv_eq : Rv I = ∑ ts ∈ TS I, Bv I ^ eR I ts := by
  unfold Rv TS eR
  rw [prod_congr rfl (fun v _ => Rfac I v), prod_univ_sum]
  apply sum_congr rfl; intro ts _
  rw [prod_pow_eq_pow_sum]
theorem BEv_eq : BEv I = Bv I ^ kr I (fun _ => I.nU) := by
  unfold BEv kr
  have := sum_pos I (fun i => beta I ^ i * I.nU)
  rw [this]
  simp only [Xv, ← pow_mul]
  rw [prod_pow_eq_pow_sum]
theorem count_le (m : Fin I.nU → Fin I.k) (j : Idx I) : aD I m j ≤ I.nU := by
  rcases j with ⟨v, c⟩ | v
  · simp only [aD, FairMatchingInstance.colorCount]
    exact (card_filter_le _ _).trans (by simp)
  · simp only [aD, FairMatchingInstance.load]
    exact (card_filter_le _ _).trans (by simp)
theorem eP_eq (m : Fin I.nU → Fin I.k) : eP I m = kr I (aD I m) := by
  classical
  unfold eP kr
  rw [sum_add_distrib, Fintype.sum_sum_type]
  congr 1
  · rw [sum_fiber (fun u => (m u, I.col u)) (fun p => beta I ^ pos I (.inl p))]
    apply sum_congr rfl; intro p _
    simp only [aD, FairMatchingInstance.colorCount]
    rw [mul_comm]; congr 2
    ext u; simp [Prod.ext_iff]
  · rw [sum_fiber (fun u => m u) (fun v => beta I ^ pos I (.inr v))]
    apply sum_congr rfl; intro v _
    simp only [aD, FairMatchingInstance.load]
    rw [mul_comm]
theorem eR_eq (ts : Fin I.k → (Σ _ : ℕ, Fin I.nC → ℕ) × ℕ) : eR I ts = kr I (bD I ts) := by
  unfold eR eLoc kr
  rw [sum_add_distrib, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl
theorem kr_add (a b : Idx I → ℕ) : kr I a + kr I b = kr I (a + b) := by
  unfold kr; rw [← sum_add_distrib]; apply sum_congr rfl; intro j _; simp [mul_add]
theorem bD_le (ts : Fin I.k → (Σ _ : ℕ, Fin I.nC → ℕ) × ℕ) (j : Idx I) : bD I ts j ≤ I.nU := by
  rcases j with ⟨v, c⟩ | v <;> exact Nat.sub_le _ _
theorem key_iff (m : Fin I.nU → Fin I.k) (ts : Fin I.k → (Σ _ : ℕ, Fin I.nC → ℕ) × ℕ) :
    kr I (aD I m + bD I ts) = kr I (fun _ => I.nU) ↔ aD I m + bD I ts = fun _ => I.nU := by
  constructor
  · intro h
    refine digits_eq (pos I) (pos_inj I) (beta I) (by unfold beta; omega) _ _ (fun j => ?_)
      (fun j => by unfold beta; omega) h
    have h1 := count_le I m j; have h2 := bD_le I ts j
    simp only [Pi.add_apply]; unfold beta; omega
  · intro h; rw [h]
theorem card_bound : (LP I ×ˢ TS I).card < Bv I := by
  have hLP : (LP I).card ≤ I.k ^ I.nU := by
    unfold LP; rw [Fintype.card_piFinset]
    calc ∏ u : Fin I.nU, (univ.filter (fun v => I.adj u v = true)).card
        ≤ ∏ _u : Fin I.nU, I.k := prod_le_prod' (fun u _ => (card_filter_le _ _).trans (by simp))
      _ = I.k ^ I.nU := by simp
  have hLv : (Lv I).card ≤ (I.nU + 1) ^ (I.nC + 2) := by
    unfold Lv; rw [card_product, card_sigma]
    have h1 : ∑ mv ∈ range (I.nU + 1), (Fintype.piFinset (fun _ : Fin I.nC => win I mv)).card
        ≤ (I.nU + 1) * (I.nU + 1) ^ I.nC := by
      calc ∑ mv ∈ range (I.nU + 1), (Fintype.piFinset (fun _ : Fin I.nC => win I mv)).card
          ≤ ∑ _mv ∈ range (I.nU + 1), (I.nU + 1) ^ I.nC := by
            apply sum_le_sum; intro mv _
            rw [Fintype.card_piFinset]
            calc ∏ _c : Fin I.nC, (win I mv).card ≤ ∏ _c : Fin I.nC, (I.nU + 1) :=
                  prod_le_prod' (fun c _ => (card_filter_le _ _).trans (by simp))
              _ = (I.nU + 1) ^ I.nC := by simp
        _ = (I.nU + 1) * (I.nU + 1) ^ I.nC := by simp
    have h2 : (Yset I).card ≤ I.nU + 1 := (card_filter_le _ _).trans (by simp)
    calc _ ≤ (I.nU + 1) * (I.nU + 1) ^ I.nC * (I.nU + 1) := Nat.mul_le_mul h1 h2
      _ = (I.nU + 1) ^ (I.nC + 2) := by ring
  have hTS : (TS I).card ≤ ((I.nU + 1) ^ (I.nC + 2)) ^ I.k := by
    unfold TS; rw [Fintype.card_piFinset]; simp only [prod_const, card_univ, Fintype.card_fin]
    exact Nat.pow_le_pow_left hLv _
  have hK : I.k ≤ 2 ^ I.k := (Nat.lt_two_pow_self (n := I.k)).le
  have hn : I.nU + 1 ≤ 2 ^ I.nU := Nat.lt_two_pow_self (n := I.nU)
  rw [card_product]
  calc (LP I).card * (TS I).card ≤ I.k ^ I.nU * ((I.nU + 1) ^ (I.nC + 2)) ^ I.k :=
        Nat.mul_le_mul hLP hTS
    _ ≤ (2 ^ I.k) ^ I.nU * ((2 ^ I.nU) ^ (I.nC + 2)) ^ I.k :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hK _)
          (Nat.pow_le_pow_left (Nat.pow_le_pow_left hn _) _)
    _ = 2 ^ (I.k * I.nU * (I.nC + 3)) := by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]; ring_nf
    _ < Bv I := by
        unfold Bv Zexp
        exact Nat.pow_lt_pow_right (by norm_num) (by omega)
def mvOf (m : Fin I.nU → Fin I.k) (v : Fin I.k) : ℕ :=
  I.nU - univ.sup (fun c => I.nU - I.colorCount m v c)
theorem char : (∃ p ∈ LP I ×ˢ TS I, kr I (aD I p.1 + bD I p.2) = kr I (fun _ => I.nU)) ↔
    I.IsYes := by
  constructor
  · rintro ⟨⟨m, ts⟩, hp, he⟩
    rw [key_iff] at he
    rw [mem_product] at hp; obtain ⟨hm, hts⟩ := hp
    simp only [LP, Fintype.mem_piFinset, mem_filter, mem_univ, true_and] at hm
    simp only [TS, Fintype.mem_piFinset] at hts
    refine ⟨m, hm, ?_, ?_⟩
    · intro v c c'
      have hL := hts v
      simp only [Lv, mem_product, mem_sigma, Fintype.mem_piFinset, mem_range, win, mem_filter] at hL
      obtain ⟨⟨_, hx⟩, _⟩ := hL
      have e1 := congrFun he (.inl (v, c)); have e2 := congrFun he (.inl (v, c'))
      simp only [Pi.add_apply, aD, bD] at e1 e2
      have h1 := hx c; have h2 := hx c'
      have k1 : I.colorCount m v c ≤ I.nU := count_le I m (.inl (v, c))
      have k2 : I.colorCount m v c' ≤ I.nU := count_le I m (.inl (v, c'))
      omega
    · intro v
      have hL := hts v
      simp only [Lv, Yset, mem_product, mem_range, mem_filter] at hL
      obtain ⟨_, hy1, hy2, hy3⟩ := hL
      have e1 := congrFun he (.inr v)
      simp only [Pi.add_apply, aD, bD] at e1
      have k1 : I.load m v ≤ I.nU := count_le I m (.inr v)
      constructor <;> omega
  · rintro ⟨m, hm, hf, hq⟩
    refine ⟨(m, fun v => ⟨⟨mvOf I m v, fun c => I.colorCount m v c⟩, I.load m v⟩), ?_, ?_⟩
    · rw [mem_product]; constructor
      · simp only [LP, Fintype.mem_piFinset, mem_filter, mem_univ, true_and]; exact hm
      · simp only [TS, Fintype.mem_piFinset]; intro v
        simp only [Lv, Yset, mem_product, mem_sigma, Fintype.mem_piFinset, mem_range, win,
          mem_filter]
        have kl : I.load m v ≤ I.nU := count_le I m (.inr v)
        refine ⟨⟨by unfold mvOf; omega, fun c => ⟨?_, ?_, ?_⟩⟩, by omega, hq v⟩
        · have : I.colorCount m v c ≤ I.nU := count_le I m (.inl (v, c)); omega
        · have hs := le_sup (f := fun c => I.nU - I.colorCount m v c) (mem_univ c)
          have : I.colorCount m v c ≤ I.nU := count_le I m (.inl (v, c))
          unfold mvOf; omega
        · obtain ⟨c0, -, hc0⟩ := exists_mem_eq_sup univ ⟨c, mem_univ c⟩
            (fun c => I.nU - I.colorCount m v c)
          have h0 : I.colorCount m v c0 ≤ I.nU := count_le I m (.inl (v, c0))
          have hfc := hf v c c0
          unfold mvOf; rw [hc0]; omega
    · show kr I (aD I m + bD I _) = kr I (fun _ => I.nU)
      rw [key_iff]; funext j
      rcases j with ⟨v, c⟩ | v
      · have : I.colorCount m v c ≤ I.nU := count_le I m (.inl (v, c))
        simp only [Pi.add_apply, aD, bD]; omega
      · have : I.load m v ≤ I.nU := count_le I m (.inr v)
        simp only [Pi.add_apply, aD, bD]; omega
theorem decide_iff : (Pv I * Rv I / BEv I) % Bv I ≠ 0 ↔ I.IsYes := by
  classical
  have hPR : Pv I * Rv I = ∑ p ∈ LP I ×ˢ TS I, 1 * Bv I ^ kr I (aD I p.1 + bD I p.2) := by
    rw [Pv_eq, Rv_eq, sum_mul_sum, sum_product]
    apply sum_congr rfl; intro m _; apply sum_congr rfl; intro ts _
    rw [one_mul, ← pow_add, eP_eq, eR_eq, kr_add]
  have hB : 1 ≤ Bv I := Nat.one_le_two_pow
  have hc : ∀ q, ∑ j ∈ (LP I ×ˢ TS I).filter (fun j => kr I (aD I j.1 + bD I j.2) = q),
      (fun _ => 1) j < Bv I := by
    intro q
    simp only [sum_const, smul_eq_mul, mul_one]
    exact lt_of_le_of_lt (card_filter_le _ _) (card_bound I)
  have hx := extract (LP I ×ˢ TS I) (fun j => kr I (aD I j.1 + bD I j.2)) (fun _ => 1) (Bv I)
    (kr I (fun _ => I.nU)) hB hc
  rw [hPR, BEv_eq, hx, ← char I]
  simp only [sum_const, smul_eq_mul, mul_one]
  rw [Ne, card_eq_zero, filter_eq_empty_iff]
  push Not
  exact Iff.rfl
end FourBlockIP.FPT.T13.M
end
namespace FourBlockIP.FPT.T13
open FourBlockIP.FPT.Supplement
variable (I : FairMatchingInstance)
theorem decide_iff : (Pv I * Rv I / BEv I) % Bv I ≠ 0 ↔ I.IsYes := M.decide_iff I
end FourBlockIP.FPT.T13
section
namespace FourBlockIP.FPT.T13
open FourBlockIP.FPT FourBlockIP.FPT.Supplement
def O (o : BOp) : Stmt := .op o
def seqL (l : List Stmt) : Stmt := l.foldr Stmt.seq .skip
def prologue : Stmt := seqL ([
    O (.add 0 0 0), O (.add 0 0 0), O (.add 0 0 0), O (.add 0 0 0),
    O (.add 0 0 0), O (.add 0 0 0), O (.add 0 0 0),          
    O (.store 0 1),                                          
    O (.const 1 1), O (.add 1 0 1), O (.store 1 2),          
    O (.const 2 1)] ++
  ((List.range 38).map fun i => seqL [O (.add 1 1 2), O (.store 1 (i + 3))]) ++  
  [ O (.const 3 128), O (.div 1 0 3),                       
    O (.const 3 1), O (.sub 2 0 3),                         
    O (.const 3 41),
    .loop 3 1 (seqL [O (.load 4 3), O (.add 5 2 3), O (.store 5 4), O (.const 6 1),
      O (.add 3 3 6)])])
def header : Stmt := seqL [
  O (.const 20 1), O (.add 21 2 20), O (.load 3 21),
  O (.add 21 21 20), O (.load 4 21),
  O (.add 21 21 20), O (.load 5 21),
  O (.add 21 21 20), O (.load 6 21),
  O (.add 21 21 20), O (.load 7 21),
  O (.add 21 21 20), O (.load 8 21),
  O (.add 9 21 5), O (.add 10 9 3),
  O (.add 11 2 1), O (.add 11 11 20)]
def powLoop (p j a e : ℕ) : Stmt := seqL [
  O (.const p 1), O (.const j 1),
  .loop j e (seqL [O (.mul p p a), O (.add j j 20)])]
def xphase : Stmt := seqL [
  O (.const 20 1), O (.const 21 2),
  O (.add 12 3 3), O (.add 12 12 21),                        
  O (.add 22 5 20), O (.mul 13 4 22),                        
  O (.const 23 3), O (.add 22 5 23), O (.mul 22 22 3), O (.mul 22 22 4),
  O (.add 22 22 20),                                         
  O (.const 14 1), O (.const 23 1),
  .loop 23 22 (seqL [O (.mul 14 14 21), O (.add 23 23 20)]), 
  O (.copy 24 14), O (.const 25 0), O (.sub 27 13 20),
  .loop 25 27 (seqL [
    O (.add 28 11 25), O (.store 28 24),                     
    powLoop 29 30 24 12, O (.copy 24 29),                    
    O (.add 25 25 20)])]
def pphase : Stmt := seqL [
  O (.const 20 1), O (.const 15 1), O (.const 31 0), O (.sub 32 3 20),
  .loop 31 32 (seqL [
    O (.const 33 0), O (.const 34 0), O (.sub 35 4 20),
    .loop 34 35 (seqL [
      O (.mul 36 31 4), O (.add 36 36 34), O (.add 36 36 10), O (.add 36 36 20),
      O (.load 37 36),                                       
      .ite 20 37 (seqL [
        O (.add 38 9 20), O (.add 38 38 31), O (.load 38 38),   
        O (.mul 39 34 5), O (.add 39 39 38), O (.add 39 39 11), O (.load 39 39),
        O (.mul 40 4 5), O (.add 40 40 34), O (.add 40 40 11), O (.load 40 40),
        O (.mul 39 39 40), O (.add 33 33 39)]) .skip,
      O (.add 34 34 20)]),
    O (.mul 15 15 33), O (.add 31 31 20)])]
def rphase : Stmt := seqL [
  O (.const 20 1), O (.const 16 1), O (.const 18 0), O (.sub 33 4 20),
  .loop 18 33 (seqL [
    O (.const 19 0), O (.const 21 0),
    .loop 21 3 (seqL [                                       
      O (.const 22 1), O (.const 23 0), O (.sub 34 5 20),
      .loop 23 34 (seqL [                                    
        O (.const 24 0), O (.copy 25 21), O (.add 26 21 6),
        .ite 26 3 .skip (O (.copy 26 3)),                    
        O (.mul 35 18 5), O (.add 35 35 23), O (.add 35 35 11), O (.load 36 35),
        .loop 25 26 (seqL [                                  
          O (.sub 29 3 25), powLoop 27 28 36 29,
          O (.add 24 24 27), O (.add 25 25 20)]),
        O (.mul 22 22 24), O (.add 23 23 20)]),
      O (.add 19 19 22), O (.add 21 21 20)]),
    O (.const 30 0), O (.const 31 0),
    O (.mul 37 4 5), O (.add 37 37 18), O (.add 37 37 11), O (.load 36 37),
    .loop 31 3 (seqL [                                       
      .ite 7 31 (.ite 31 8 (seqL [O (.sub 29 3 31), powLoop 27 28 36 29,
        O (.add 30 30 27)]) .skip) .skip,
      O (.add 31 31 20)]),
    O (.mul 38 19 30), O (.mul 16 16 38), O (.add 18 18 20)])]
def ephase : Stmt := seqL [
  O (.const 20 1), O (.const 17 1), O (.const 18 0), O (.sub 19 13 20),
  .loop 18 19 (seqL [
    O (.add 21 11 18), O (.load 22 21), powLoop 23 24 22 3,
    O (.mul 17 17 23), O (.add 18 18 20)]),
  O (.mul 25 15 16), O (.div 25 25 17), O (.mod 25 25 14),
  .ite 20 25 (O (.const 1 1)) (O (.const 1 0)),
  O (.const 0 1)]
def mainProg : Stmt := seqL [prologue, header, xphase, pphase, rphase, ephase]
def Triple (s : Stmt) (pre post : Store → Prop) (bound : ℕ) : Prop :=
  ∀ σ, pre σ → ∃ σ' c, Exec s σ σ' c ∧ post σ' ∧ c ≤ bound
theorem Triple.seq {s t : Stmt} {P Q R : Store → Prop} {b₁ b₂ : ℕ}
    (h₁ : Triple s P Q b₁) (h₂ : Triple t Q R b₂) : Triple (.seq s t) P R (b₁ + b₂) := by
  intro σ hσ
  obtain ⟨σ₁, c₁, e₁, q₁, k₁⟩ := h₁ σ hσ
  obtain ⟨σ₂, c₂, e₂, q₂, k₂⟩ := h₂ σ₁ q₁
  exact ⟨σ₂, c₁ + c₂, .seq e₁ e₂, q₂, by omega⟩
theorem Triple.skip {P : Store → Prop} : Triple .skip P P 0 :=
  fun σ h => ⟨σ, 0, .skip σ, h, le_rfl⟩
variable (I : FairMatchingInstance)
def Ln : ℕ := I.encode.length
def Base : ℕ := 128 * Ln I - 1
def colBase : ℕ := Base I + 6 + I.nC
def adjBase : ℕ := colBase I + I.nU
def XA : ℕ := Base I + Ln I + 1
def Tn : ℕ := I.k * (I.nC + 1)
def Inp (σ : Store) : Prop := ∀ j < Ln I, σ (Base I + 1 + j) = I.encode.getD j 0
def St1 (σ : Store) : Prop := Inp I σ ∧ σ 1 = Ln I ∧ σ 2 = Base I
def St2 (σ : Store) : Prop :=
  Inp I σ ∧ σ 1 = Ln I ∧ σ 2 = Base I ∧ σ 3 = I.nU ∧ σ 4 = I.k ∧ σ 5 = I.nC ∧
  σ 6 = I.ell ∧ σ 7 = I.qMinus ∧ σ 8 = I.qPlus ∧ σ 9 = colBase I ∧ σ 10 = adjBase I ∧
  σ 11 = XA I
def St3 (σ : Store) : Prop :=
  St2 I σ ∧ σ 12 = beta I ∧ σ 13 = Tn I ∧ σ 14 = Bv I ∧
  ∀ idx < Tn I, σ (XA I + idx) = Xv I idx
def St4 (σ : Store) : Prop := St3 I σ ∧ σ 15 = Pv I
def St5 (σ : Store) : Prop := St4 I σ ∧ σ 16 = Rv I
def Final (σ : Store) : Prop :=
  σ 0 = 1 ∧ σ 1 = if (Pv I * Rv I / BEv I) % Bv I ≠ 0 then 1 else 0
def Init (σ : Store) : Prop := σ = (initState I.encode []).reg
def cost0 : ℕ := 8 * Ln I + 200
def cost1 : ℕ := 40
def cost2 : ℕ :=
  100 + 4 * (I.k * I.nU * (I.nC + 3) + 1) + Tn I * (8 * I.nU + 40)
def cost3 : ℕ := 20 + I.nU * (20 + 40 * I.k)
def cost4 : ℕ := 20 + I.k * (60 + (I.nU + 1) * (20 + I.nC * (40 + (I.nU + 1) * (4 * I.nU + 20)))
  + (I.nU + 1) * (4 * I.nU + 40))
def cost5 : ℕ := 40 + Tn I * (4 * I.nU + 20)
theorem encode_length : Ln I = 6 + I.nC + I.nU + I.nU * I.k := by
  unfold Ln FairMatchingInstance.encode
  simp [List.length_flatten, Function.comp_def, List.sum_ofFn]
  ring
theorem Ln_ge : 6 ≤ Ln I := by rw [encode_length]; omega
theorem Base_ge : 767 ≤ Base I := by
  have := Ln_ge I; unfold Base; omega
theorem gd_right {α} (l1 l2 : List α) (j : ℕ) (d : α) :
    (l1 ++ l2).getD (l1.length + j) d = l2.getD j d := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega)]; simp
theorem gd_left {α} (l1 l2 : List α) (i : ℕ) (d : α) (h : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem flat_get {k : ℕ} : ∀ (n : ℕ) (f : Fin n → Fin k → ℤ) (u : Fin n) (v : Fin k),
    (List.ofFn fun u => List.ofFn (f u)).flatten.getD (u.val * k + v.val) 0 = f u v := by
  intro n
  induction n with
  | zero => intro f u; exact u.elim0
  | succ n ih =>
    intro f u v
    rw [List.ofFn_succ, List.flatten_cons]
    cases u using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, zero_mul, zero_add]
      rw [gd_left _ _ _ _ (by simp)]
      simp [List.getD_eq_getElem?_getD]
    | succ u =>
      have : (u.succ.val) * k + v.val = (List.ofFn (f 0)).length + (u.val * k + v.val) := by
        simp [Fin.val_succ]; ring
      rw [this, gd_right]
      exact ih (fun i => f i.succ) u v
theorem encode_header :
    I.encode.getD 0 0 = I.nU ∧ I.encode.getD 1 0 = I.k ∧ I.encode.getD 2 0 = I.nC ∧
    I.encode.getD 3 0 = I.ell ∧ I.encode.getD 4 0 = I.qMinus ∧ I.encode.getD 5 0 = I.qPlus := by
  simp [FairMatchingInstance.encode]
theorem encode_col (u : Fin I.nU) :
    I.encode.getD (6 + I.nC + u.val) 0 = ((I.col u : ℕ) : ℤ) := by
  unfold FairMatchingInstance.encode
  rw [gd_left _ _ _ _ (by simp; omega)]
  have : 6 + I.nC + u.val = ([(I.nU : ℤ), I.k, I.nC, I.ell, I.qMinus, I.qPlus] ++
      (List.range I.nC).map (fun c => (c : ℤ))).length + u.val := by simp; omega
  rw [this, gd_right]
  simp [List.getD_eq_getElem?_getD]
theorem encode_adj (u : Fin I.nU) (v : Fin I.k) :
    I.encode.getD (6 + I.nC + I.nU + (u.val * I.k + v.val)) 0 =
      if I.adj u v then 1 else 0 := by
  unfold FairMatchingInstance.encode
  have : 6 + I.nC + I.nU + (u.val * I.k + v.val) =
      ([(I.nU : ℤ), I.k, I.nC, I.ell, I.qMinus, I.qPlus] ++
      (List.range I.nC).map (fun c => (c : ℤ)) ++ List.ofFn (fun u => ((I.col u : ℕ) : ℤ))).length
        + (u.val * I.k + v.val) := by simp; omega
  rw [this, gd_right]
  exact flat_get I.nU (fun u v => if I.adj u v then (1 : ℤ) else 0) u v
end FourBlockIP.FPT.T13
end
section
namespace FourBlockIP.FPT.T13
theorem loop_rule {a b : ℕ} {s : Stmt} (Inv : ℕ → Store → Prop) (N cb : ℕ)
    (hcond : ∀ k σ, Inv k σ → (σ a ≤ σ b ↔ k < N))
    (hstep : ∀ k < N, ∀ σ, Inv k σ → ∃ σ' c, Exec s σ σ' c ∧ Inv (k + 1) σ' ∧ c ≤ cb) :
    ∀ σ, Inv 0 σ → ∃ σ' c, Exec (.loop a b s) σ σ' c ∧ Inv N σ' ∧ c ≤ N * (cb + 2) + 2 := by
  suffices H : ∀ m k, k + m = N → ∀ σ, Inv k σ →
      ∃ σ' c, Exec (.loop a b s) σ σ' c ∧ Inv N σ' ∧ c ≤ m * (cb + 2) + 2 by
    intro σ h; exact H N 0 (by omega) σ h
  intro m
  induction m with
  | zero =>
    intro k hk σ h
    have hk' : k = N := by omega
    subst hk'
    refine ⟨σ, 2, .loopF (by rw [hcond k σ h]; omega), h, by omega⟩
  | succ m ih =>
    intro k hk σ h
    have hlt : k < N := by omega
    obtain ⟨σ₁, c₁, e₁, h₁, hc₁⟩ := hstep k hlt σ h
    obtain ⟨σ₂, c₂, e₂, h₂, hc₂⟩ := ih (k + 1) (by omega) σ₁ h₁
    refine ⟨σ₂, c₁ + c₂ + 2, .loopT ((hcond k σ h).2 hlt) e₁ e₂, h₂, ?_⟩
    have : (m + 1) * (cb + 2) + 2 = m * (cb + 2) + 2 + (cb + 2) := by ring
    omega
theorem Triple.op (o : BOp) {P Q : Store → Prop} (h : ∀ σ, P σ → Q (o.eval σ)) :
    Triple (.op o) P Q 1 := fun σ hσ => ⟨_, 1, .op o σ, h σ hσ, le_rfl⟩
theorem Triple.mono {s : Stmt} {P Q : Store → Prop} {b b' : ℕ} (h : Triple s P Q b) (hb : b ≤ b') :
    Triple s P Q b' := fun σ hσ => by
  obtain ⟨σ', c, e, q, k⟩ := h σ hσ; exact ⟨σ', c, e, q, by omega⟩
theorem Triple.conseq {s : Stmt} {P P' Q Q' : Store → Prop} {b : ℕ} (h : Triple s P Q b)
    (hp : ∀ σ, P' σ → P σ) (hq : ∀ σ, Q σ → Q' σ) : Triple s P' Q' b := fun σ hσ => by
  obtain ⟨σ', c, e, q, k⟩ := h σ (hp σ hσ); exact ⟨σ', c, e, hq σ' q, k⟩
theorem Triple.ite {a b : ℕ} {s t : Stmt} {P Q : Store → Prop} {b₁ b₂ : ℕ}
    (h₁ : Triple s (fun σ => P σ ∧ σ a ≤ σ b) Q b₁) (h₂ : Triple t (fun σ => P σ ∧ ¬ σ a ≤ σ b) Q b₂) :
    Triple (.ite a b s t) P Q (max b₁ b₂ + 2) := by
  intro σ hσ
  by_cases hc : σ a ≤ σ b
  · obtain ⟨σ', c, e, q, k⟩ := h₁ σ ⟨hσ, hc⟩
    exact ⟨σ', c + 1, .iteT hc e, q, by omega⟩
  · obtain ⟨σ', c, e, q, k⟩ := h₂ σ ⟨hσ, hc⟩
    exact ⟨σ', c + 2, .iteF hc e, q, by omega⟩
theorem Triple.loop {a b : ℕ} {s : Stmt} (Inv : ℕ → Store → Prop) (N cb : ℕ)
    (hcond : ∀ k σ, Inv k σ → (σ a ≤ σ b ↔ k < N))
    (hstep : ∀ k < N, Triple s (fun σ => Inv k σ) (Inv (k + 1)) cb) :
    Triple (.loop a b s) (Inv 0) (Inv N) (N * (cb + 2) + 2) :=
  fun σ h => loop_rule Inv N cb hcond (fun k hk σ h => hstep k hk σ h) σ h
theorem seqL_cons (s : Stmt) (l : List Stmt) : seqL (s :: l) = .seq s (seqL l) := rfl
theorem seqL_nil : seqL [] = .skip := rfl
end FourBlockIP.FPT.T13
end
section
namespace FourBlockIP.FPT.T13
open FourBlockIP.FPT FourBlockIP.FPT.Supplement
theorem exec_ops : ∀ (l : List BOp) (σ : Store),
    Exec (seqL (l.map Stmt.op)) σ (l.foldl (fun σ o => o.eval σ) σ) l.length
  | [], σ => .skip σ
  | o :: l, σ => by
    have := Exec.seq (Exec.op o σ) (exec_ops l (o.eval σ))
    simpa [seqL, List.foldl, Nat.add_comm] using this
theorem upd_ne {σ : Store} {a b : ℕ} {v : ℤ} (h : b ≠ a) : Function.update σ a v b = σ b :=
  Function.update_of_ne h _ _
def hdrOps : List BOp := [.const 20 1, .add 21 2 20, .load 3 21,
    .add 21 21 20, .load 4 21, .add 21 21 20, .load 5 21, .add 21 21 20, .load 6 21,
    .add 21 21 20, .load 7 21, .add 21 21 20, .load 8 21,
    .add 9 21 5, .add 10 9 3, .add 11 2 1, .add 11 11 20]
theorem hdr_abs (σ : Store) (B L : ℕ) (hB : 767 ≤ B) (h1 : σ 1 = L) (h2 : σ 2 = B) :
    let S := hdrOps.foldl (fun σ o => o.eval σ) σ
    S 1 = L ∧ S 2 = B ∧ S 3 = σ (B + 1) ∧ S 4 = σ (B + 2) ∧ S 5 = σ (B + 3) ∧
    S 6 = σ (B + 4) ∧ S 7 = σ (B + 5) ∧ S 8 = σ (B + 6) ∧
    S 9 = B + 6 + σ (B + 3) ∧ S 10 = B + 6 + σ (B + 3) + σ (B + 1) ∧ S 11 = B + L + 1 ∧
    ∀ x, 40 < x → S x = σ x := by
  intro S
  simp only [S, hdrOps, List.foldl, BOp.eval]
  have hne : ∀ n : ℕ, n ≤ 60 → (B = n) = False := fun n hn => by simp; omega
  have t1 : ((B:ℤ) + 1).toNat = B + 1 := by omega
  have t2 : ((B:ℤ) + 1 + 1).toNat = B + 2 := by omega
  have t3 : ((B:ℤ) + 1 + 1 + 1).toNat = B + 3 := by omega
  have t4 : ((B:ℤ) + 1 + 1 + 1 + 1).toNat = B + 4 := by omega
  have t5 : ((B:ℤ) + 1 + 1 + 1 + 1 + 1).toNat = B + 5 := by omega
  have t6 : ((B:ℤ) + 1 + 1 + 1 + 1 + 1 + 1).toNat = B + 6 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx => ?_⟩
  rotate_left 11
  · have hxn : ∀ n : ℕ, n ≤ 40 → (x = n) = False := fun n hn => by simp; omega
    simp [Function.update_apply, hxn]
  all_goals simp [h1, h2, hne, t1, t2, t3, t4, t5, t6]
  all_goals ring
theorem exec_seqL_append : ∀ (l1 l2 : List Stmt) {σ σ1 σ2 : Store} {c1 c2 : ℕ},
    Exec (seqL l1) σ σ1 c1 → Exec (seqL l2) σ1 σ2 c2 → Exec (seqL (l1 ++ l2)) σ σ2 (c1 + c2)
  | [], l2, σ, σ1, σ2, c1, c2, h1, h2 => by
    cases h1; simpa using h2
  | s :: l1, l2, σ, σ1, σ2, c1, c2, h1, h2 => by
    cases h1 with
    | seq e1 e2 =>
      have := Exec.seq e1 (exec_seqL_append l1 l2 e2 h2)
      simpa [seqL, Nat.add_assoc] using this
theorem Triple.seqL_append {l1 l2 : List Stmt} {P Q R : Store → Prop} {b1 b2 : ℕ}
    (h1 : Triple (seqL l1) P Q b1) (h2 : Triple (seqL l2) Q R b2) :
    Triple (seqL (l1 ++ l2)) P R (b1 + b2) := by
  intro σ hσ
  obtain ⟨σ₁, c₁, e₁, q₁, k₁⟩ := h1 σ hσ
  obtain ⟨σ₂, c₂, e₂, q₂, k₂⟩ := h2 σ₁ q₁
  exact ⟨σ₂, c₁ + c₂, exec_seqL_append l1 l2 e₁ e₂, q₂, by omega⟩
def dblOps : List BOp := [.add 0 0 0, .add 0 0 0, .add 0 0 0, .add 0 0 0,
    .add 0 0 0, .add 0 0 0, .add 0 0 0]
def pro1Ops : List BOp := [.store 0 1, .const 1 1, .add 1 0 1, .store 1 2, .const 2 1]
def pro3Ops : List BOp := [.const 3 128, .div 1 0 3, .const 3 1, .sub 2 0 3, .const 3 41]
def bodyOps : List BOp := [.load 4 3, .add 5 2 3, .store 5 4, .const 6 1, .add 3 3 6]
def stepS (i : ℕ) : Stmt := seqL [O (.add 1 1 2), O (.store 1 (i + 3))]
theorem prologue_eq : prologue = seqL ((((dblOps ++ pro1Ops).map Stmt.op) ++
    (List.range 38).map stepS) ++
    ((pro3Ops.map Stmt.op) ++ [.loop 3 1 (seqL (bodyOps.map Stmt.op))])) := rfl
theorem dbl_abs (σ : Store) : dblOps.foldl (fun σ o => o.eval σ) σ =
    Function.update σ 0 (128 * σ 0) := by
  simp only [dblOps, List.foldl, BOp.eval, Function.update_self, Function.update_idem]
  congr 1; ring
theorem pro1_abs (σ : Store) (M : ℕ) (hM : 768 ≤ M) (h0 : σ 0 = M) :
    let S := pro1Ops.foldl (fun σ o => o.eval σ) σ
    S 0 = M ∧ S 1 = M + 1 ∧ S 2 = 1 ∧ S M = σ 1 ∧ S (M + 1) = σ 2 ∧
    ∀ x, 3 ≤ x → x < M → S x = σ x := by
  intro S
  simp only [S, pro1Ops, List.foldl, BOp.eval]
  have hne : ∀ n : ℕ, n ≤ 60 → (M = n) = False := fun n hn => by simp; omega
  have hne' : ∀ n : ℕ, n ≤ 60 → (n = M) = False := fun n hn => by simp; omega
  have t1 : ((M:ℤ) + 1).toNat = M + 1 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, fun x hx hx' => ?_⟩
  rotate_left 5
  · have hxn : ∀ n : ℕ, n ≤ 2 → (x = n) = False := fun n hn => by simp; omega
    have hxm : (x = M) = False := by simp; omega
    have hxm1 : (x = M + 1) = False := by simp; omega
    simp [h0, t1, Function.update_apply, hxn, hxm, hxm1, hne']
  all_goals simp [h0, t1, hne, hne', Function.update_apply]
theorem step_abs (σ : Store) (M i : ℕ) (hM : 768 ≤ M) (hi : i < 38) (h2 : σ 2 = 1)
    (h1 : σ 1 = M + 1 + i) :
    let S := [BOp.add 1 1 2, .store 1 (i + 3)].foldl (fun σ o => o.eval σ) σ
    S 1 = M + 1 + (i + 1 : ℕ) ∧ S (M + (i + 2)) = σ (i + 3) ∧
    ∀ x, x ≠ 1 → x ≠ M + (i + 2) → S x = σ x := by
  intro S
  simp only [S, List.foldl, BOp.eval]
  have t1 : ((M:ℤ) + 1 + i + 1).toNat = M + (i + 2) := by omega
  have hne : (i + 3 = 1) = False := by simp
  have hne2 : (i + 3 = M + (i + 2)) = False := by simp; omega
  have hne3 : (1 = M + (i + 2)) = False := by simp; omega
  refine ⟨?_, ?_, fun x hx hx' => ?_⟩
  · simp [Function.update_apply, h1, h2]
    split_ifs <;> omega
  · simp [Function.update_apply, h1, h2, t1, hne, hne2]
  · simp [Function.update_apply, h1, h2, t1, hx, hx']
theorem body_abs (σ : Store) (Bs j : ℕ) (hB : 767 ≤ Bs) (h2 : σ 2 = Bs) (h3 : σ 3 = j) :
    let S := bodyOps.foldl (fun σ o => o.eval σ) σ
    S 1 = σ 1 ∧ S 2 = σ 2 ∧ S 3 = j + 1 ∧ S (Bs + j) = σ j ∧
    ∀ x, 6 < x → x ≠ Bs + j → S x = σ x := by
  intro S
  simp only [S, bodyOps, List.foldl, BOp.eval]
  have t1 : ((Bs:ℤ) + j).toNat = Bs + j := by omega
  have t0 : ((j:ℤ)).toNat = j := by omega
  have hne : ∀ n : ℕ, n ≤ 6 → (Bs + j = n) = False := fun n hn => by simp; omega
  have hne' : ∀ n : ℕ, n ≤ 6 → (n = Bs + j) = False := fun n hn => by simp; omega
  refine ⟨?_, ?_, ?_, ?_, fun x hx hx' => ?_⟩
  rotate_left 4
  · have hxn : ∀ n : ℕ, n ≤ 6 → (x = n) = False := fun n hn => by simp; omega
    simp [Function.update_apply, h2, h3, t1, hxn, hx']
  all_goals simp [Function.update_apply, h2, h3, t0, t1, hne, hne']
theorem pro3_abs (σ : Store) (L : ℕ) (h0 : σ 0 = ((128 * L : ℕ) : ℤ)) :
    let S := pro3Ops.foldl (fun σ o => o.eval σ) σ
    S 1 = L ∧ S 2 = ((128 * L : ℕ) : ℤ) - 1 ∧ S 3 = 41 ∧ ∀ x, 3 < x → S x = σ x := by
  intro S
  simp only [S, pro3Ops, List.foldl, BOp.eval]
  refine ⟨?_, ?_, ?_, fun x hx => ?_⟩
  · simp [Function.update_apply, h0]
    try omega
  · simp [Function.update_apply, h0]
  · simp [Function.update_apply]
  · have hxn : ∀ n : ℕ, n ≤ 3 → (x = n) = False := fun n hn => by simp; omega
    simp [Function.update_apply, hxn]
theorem exec_one (s : Stmt) {σ σ' : Store} {c : ℕ} (h : Exec s σ σ' c) :
    Exec (seqL [s]) σ σ' c := by
  have := Exec.seq h (Exec.skip σ'); rwa [Nat.add_zero] at this
variable (I : FairMatchingInstance)
theorem header_spec' : Triple header (St1 I) (St2 I) (cost1) := by
  intro σ ⟨hI, h1, h2⟩
  have hB := Base_ge I
  obtain ⟨eh0, eh1, eh2, eh3, eh4, eh5⟩ := encode_header I
  have hL := Ln_ge I
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, sx⟩ := hdr_abs σ (Base I) (Ln I) hB h1 h2
  have i0 : σ (Base I + 1) = I.nU := by have := hI 0 (by omega); rw [eh0, show Base I + 1 + 0 = Base I + 1 by omega] at this; exact this
  have i1 : σ (Base I + 2) = I.k := by have := hI 1 (by omega); rw [eh1, show Base I + 1 + 1 = Base I + 2 by omega] at this; exact this
  have i2 : σ (Base I + 3) = I.nC := by have := hI 2 (by omega); rw [eh2, show Base I + 1 + 2 = Base I + 3 by omega] at this; exact this
  have i3 : σ (Base I + 4) = I.ell := by have := hI 3 (by omega); rw [eh3, show Base I + 1 + 3 = Base I + 4 by omega] at this; exact this
  have i4 : σ (Base I + 5) = I.qMinus := by have := hI 4 (by omega); rw [eh4, show Base I + 1 + 4 = Base I + 5 by omega] at this; exact this
  have i5 : σ (Base I + 6) = I.qPlus := by have := hI 5 (by omega); rw [eh5, show Base I + 1 + 5 = Base I + 6 by omega] at this; exact this
  refine ⟨_, _, exec_ops hdrOps σ, ?_, by simp [hdrOps, cost1]⟩
  refine ⟨fun j hj => by rw [sx _ (by omega)]; exact hI j hj, s1, s2, by rw [s3, i0],
    by rw [s4, i1], by rw [s5, i2], by rw [s6, i3], by rw [s7, i4], by rw [s8, i5], ?_, ?_, ?_⟩
  · rw [s9, i2]; simp [colBase]
  · rw [s10, i2, i0]; simp [adjBase, colBase]
  · rw [s11]; simp [XA]
section Pro
variable (σo : Store) (M L : ℕ)
def QB (i : ℕ) (σ : Store) : Prop :=
  σ 0 = M ∧ σ 1 = M + 1 + i ∧ σ 2 = 1 ∧ (∀ t ≤ i + 1, σ (M + t) = σo (t + 1)) ∧
  ∀ x, 3 ≤ x → x < M → σ x = σo x
def LInv (Bs : ℕ) (k : ℕ) (σ : Store) : Prop :=
  σ 1 = L ∧ σ 2 = Bs ∧ σ 3 = ((41 + k : ℕ) : ℤ) ∧ (∀ t < 40 + k, σ (M + t) = σo (t + 1)) ∧
  ∀ x, 41 ≤ x → x < M → σ x = σo x
theorem phaseB (hM : 768 ≤ M) : ∀ n ≤ 38,
    Triple (seqL ((List.range n).map stepS)) (QB σo M 0) (QB σo M n) (2 * n) := by
  intro n
  induction n with
  | zero => intro _; exact Triple.skip
  | succ n ih =>
    intro hn
    rw [List.range_succ, List.map_append, show 2 * (n + 1) = 2 * n + 2 by ring]
    refine Triple.seqL_append (ih (by omega)) ?_
    intro σ ⟨h0, h1, h2, hm, hx⟩
    obtain ⟨s1, sM, sx⟩ := step_abs σ M n hM (by omega) h2 h1
    refine ⟨_, _, exec_one _ (exec_ops [BOp.add 1 1 2, .store 1 (n + 3)] σ), ?_, by simp⟩
    refine ⟨by rw [sx _ (by omega) (by omega)]; exact h0, s1, by rw [sx _ (by omega) (by omega)]; exact h2,
      fun t ht => ?_, fun x h3 hxM => by rw [sx _ (by omega) (by omega)]; exact hx x h3 hxM⟩
    rcases Nat.lt_or_ge t (n + 2) with h | h
    · rw [sx _ (by omega) (by omega)]; exact hm t (by omega)
    · have : t = n + 2 := by omega
      subst this; rw [sM, hx _ (by omega) (by omega)]
theorem phaseD (Bs : ℕ) (hB : 767 ≤ Bs) (hBM : Bs + 1 = M) (hLM : L < M) :
    Triple (.loop 3 1 (seqL (bodyOps.map Stmt.op))) (LInv σo M L Bs 0) (LInv σo M L Bs (L - 40))
      ((L - 40) * (5 + 2) + 2) := by
  refine Triple.loop _ _ _ (fun k σ h => ?_) (fun k hk => ?_)
  · obtain ⟨h1, -, h3, -⟩ := h; rw [h1, h3]; omega
  · intro σ ⟨h1, h2, h3, hm, hx⟩
    obtain ⟨s1, s2, s3, sB, sx⟩ := body_abs σ Bs (41 + k) hB h2 h3
    refine ⟨_, _, exec_ops bodyOps σ, ?_, by simp [bodyOps]⟩
    refine ⟨by rw [s1, h1], by rw [s2, h2], by rw [s3]; push_cast; ring, fun t ht => ?_,
      fun x h41 hxM => by rw [sx _ (by omega) (by omega)]; exact hx x h41 hxM⟩
    rcases Nat.lt_or_ge t (40 + k) with h | h
    · rw [sx _ (by omega) (by omega)]; exact hm t h
    · have : t = 40 + k := by omega
      subst this
      rw [show M + (40 + k) = Bs + (41 + k) by omega, sB, hx _ (by omega) (by omega),
        show 40 + k + 1 = 41 + k by omega]
end Pro
theorem prologue_spec' : Triple prologue (Init I) (St1 I) (cost0 I) := by
  have hL := Ln_ge I
  set σo := (initState I.encode []).reg with hσo
  set M := 128 * Ln I with hMdef
  have hM : 768 ≤ M := by omega
  have hBase : Base I + 1 = M := by unfold Base; omega
  have hB := Base_ge I
  rw [prologue_eq]
  have A : Triple (seqL ((dblOps ++ pro1Ops).map Stmt.op)) (Init I) (QB σo M 0) 12 := by
    intro σ hσ
    refine ⟨_, _, exec_ops _ σ, ?_, by simp [dblOps, pro1Ops]⟩
    rw [List.foldl_append, dbl_abs]
    have h0 : Function.update σ 0 (128 * σ 0) 0 = ((M : ℕ) : ℤ) := by
      rw [Function.update_self, hσ]; simp [initState, Ln, hMdef]
    obtain ⟨s0, s1, s2, sM, sM1, sx⟩ := pro1_abs _ M hM h0
    refine ⟨s0, by rw [s1]; simp, s2, fun t ht => ?_, fun x h3 hxM => ?_⟩
    · rcases Nat.lt_or_ge t 1 with h | h
      · have : t = 0 := by omega
        subst this; rw [Nat.add_zero, sM, Function.update_of_ne (by omega), hσ]
      · have : t = 1 := by omega
        subst this; rw [sM1, Function.update_of_ne (by omega), hσ]
    · rw [sx x h3 hxM, Function.update_of_ne (by omega), hσ]
  have C : Triple (seqL (pro3Ops.map Stmt.op)) (QB σo M 38) (LInv σo M (Ln I) (Base I) 0) 5 := by
    intro σ ⟨h0, h1, h2, hm, hx⟩
    obtain ⟨s1, s2, s3, sx⟩ := pro3_abs σ (Ln I) h0
    refine ⟨_, _, exec_ops _ σ, ?_, by simp [pro3Ops]⟩
    refine ⟨s1, by rw [s2]; omega, by rw [s3]; rfl,
      fun t ht => by rw [sx _ (by omega)]; exact hm t (by omega),
      fun x h41 hxM => by rw [sx _ (by omega)]; exact hx x (by omega) hxM⟩
  have D := phaseD σo M (Ln I) (Base I) hB hBase (by omega)
  have Dfin : ∀ σ, LInv σo M (Ln I) (Base I) (Ln I - 40) σ → St1 I σ := by
    intro σ ⟨h1, h2, _, hm, _⟩
    refine ⟨fun j hj => ?_, h1, h2⟩
    rw [show Base I + 1 + j = M + j by omega, hm j (by omega), hσo]
    simp [initState]
  have D' : Triple (seqL [Stmt.loop 3 1 (seqL (bodyOps.map Stmt.op))]) (LInv σo M (Ln I) (Base I) 0)
      (LInv σo M (Ln I) (Base I) (Ln I - 40)) ((Ln I - 40) * (5 + 2) + 2 + 0) := D.seq Triple.skip
  have T := Triple.seqL_append (Triple.seqL_append A (phaseB σo M hM 38 le_rfl))
    (Triple.seqL_append C D')
  refine (T.conseq (fun σ h => h) Dfin).mono ?_
  unfold cost0; omega
end FourBlockIP.FPT.T13
end
section
namespace FourBlockIP.FPT.T13
theorem exec_op_seq {o : BOp} {t : Stmt} {σ σ' : Store} {c : ℕ} (h : Exec t (o.eval σ) σ' c) :
    Exec (.seq (.op o) t) σ σ' (1 + c) := .seq (.op o σ) h
theorem powCore_spec {p j a e : ℕ} (hpj : p ≠ j) (hpa : p ≠ a) (hpe : p ≠ e) (hja : j ≠ a)
    (hje : j ≠ e) (hp20 : p ≠ 20) (hj20 : j ≠ 20) (σ : Store) (h20 : σ 20 = 1)
    (hp : σ p = 1) (hj : σ j = 1) (he : 0 ≤ σ e) :
    ∃ σ' c, Exec (.loop j e (seqL [O (.mul p p a), O (.add j j 20)])) σ σ' c ∧
      σ' p = σ a ^ (σ e).toNat ∧ (∀ r, r ≠ p → r ≠ j → σ' r = σ r) ∧
      c ≤ 4 * (σ e).toNat + 2 := by
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le he
  rw [hN, Int.toNat_natCast]
  have hcond : ∀ (k : ℕ) (τ : Store), (τ p = σ a ^ k ∧ τ j = (k : ℤ) + 1 ∧ ∀ r, r ≠ p → r ≠ j → τ r = σ r) →
      (τ j ≤ τ e ↔ k < N) := by
    rintro k τ ⟨-, hk, hf⟩
    rw [hk, hf e (Ne.symm hpe) (Ne.symm hje), hN]
    omega
  have hstep : ∀ k < N, ∀ (τ : Store),
      (τ p = σ a ^ k ∧ τ j = (k : ℤ) + 1 ∧ ∀ r, r ≠ p → r ≠ j → τ r = σ r) →
      ∃ τ' c, Exec (seqL [O (.mul p p a), O (.add j j 20)]) τ τ' c ∧
        (τ' p = σ a ^ (k + 1) ∧ τ' j = ((k + 1 : ℕ) : ℤ) + 1 ∧
          ∀ r, r ≠ p → r ≠ j → τ' r = σ r) ∧ c ≤ 2 := by
    rintro k - τ ⟨h1, h2, h3⟩
    refine ⟨_, _, .seq (.op _ τ) (.seq (.op _ _) (.skip _)), ⟨?_, ?_, ?_⟩, by norm_num⟩
    · simp only [BOp.eval, Function.update_apply, if_neg hpj, ite_true]
      rw [h1, h3 a (Ne.symm hpa) (Ne.symm hja), pow_succ]
    · simp only [BOp.eval, Function.update_apply, if_pos rfl, if_neg (Ne.symm hpj),
        if_neg (Ne.symm hj20), if_neg (Ne.symm hp20)]
      rw [h2, h3 20 (Ne.symm hp20) (Ne.symm hj20), h20]; push_cast; ring
    · intro r hrp hrj
      simp only [BOp.eval, Function.update_apply, if_neg hrp, if_neg hrj]
      exact h3 r hrp hrj
  obtain ⟨σ', c, ex, ⟨h1, -, h3⟩, hc⟩ := loop_rule (a := j) (b := e)
    (s := seqL [O (.mul p p a), O (.add j j 20)])
    (fun k τ => τ p = σ a ^ k ∧ τ j = (k : ℤ) + 1 ∧ ∀ r, r ≠ p → r ≠ j → τ r = σ r)
    N 2 hcond hstep σ ⟨by simp [hp], by simp [hj], fun r _ _ => rfl⟩
  exact ⟨σ', c, ex, h1, h3, by omega⟩
theorem powLoop_spec {p j a e : ℕ} (hpj : p ≠ j) (hpa : p ≠ a) (hpe : p ≠ e) (hja : j ≠ a)
    (hje : j ≠ e) (hp20 : p ≠ 20) (hj20 : j ≠ 20) (σ : Store) (h20 : σ 20 = 1)
    (he : 0 ≤ σ e) :
    ∃ σ' c, Exec (powLoop p j a e) σ σ' c ∧
      σ' p = σ a ^ (σ e).toNat ∧ (∀ r, r ≠ p → r ≠ j → σ' r = σ r) ∧
      c ≤ 4 * (σ e).toNat + 4 := by
  set τ := (BOp.const j 1).eval ((BOp.const p 1).eval σ) with hτ
  have hτr : ∀ r, r ≠ p → r ≠ j → τ r = σ r := by
    intro r h1 h2; simp only [hτ, BOp.eval, Function.update_apply, if_neg h1, if_neg h2]
  have hτp : τ p = 1 := by simp [hτ, BOp.eval, hpj]
  have hτj : τ j = 1 := by simp [hτ, BOp.eval]
  have hτe : τ e = σ e := hτr e (Ne.symm hpe) (Ne.symm hje)
  have hτa : τ a = σ a := hτr a (Ne.symm hpa) (Ne.symm hja)
  obtain ⟨σ', c, ex, h1, h2, hc⟩ := powCore_spec hpj hpa hpe hja hje hp20 hj20 τ
    (by rw [hτr 20 (Ne.symm hp20) (Ne.symm hj20), h20]) hτp hτj (by rw [hτe]; exact he)
  refine ⟨σ', 1 + (1 + (c + 0)), ?_, ?_, ?_, ?_⟩
  · unfold powLoop seqL
    exact exec_op_seq (exec_op_seq (.seq ex (.skip _)))
  · rw [h1, hτa, hτe]
  · intro r g1 g2; rw [h2 r g1 g2, hτr r g1 g2]
  · rw [hτe] at hc; omega
end FourBlockIP.FPT.T13
end
section
namespace FourBlockIP.FPT.T13
open FourBlockIP.FPT FourBlockIP.FPT.Supplement
variable (I : FairMatchingInstance)
theorem XA_ge : 768 ≤ XA I := by
  have := Base_ge I; unfold XA; omega
theorem Xv_succ (k : ℕ) : Xv I (k + 1) = Xv I k ^ beta I := by
  unfold Xv; rw [pow_succ, pow_mul]
theorem xphase_spec' : Triple xphase (St2 I) (St3 I) (cost2 I) := by
  intro σ hσ
  obtain ⟨hInp, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hσ
  have hXA := XA_ge I
  set τ1 := (BOp.const 23 1).eval ((BOp.const 14 1).eval ((BOp.add 22 22 20).eval
    ((BOp.mul 22 22 4).eval ((BOp.mul 22 22 3).eval ((BOp.add 22 5 23).eval
    ((BOp.const 23 3).eval ((BOp.mul 13 4 22).eval ((BOp.add 22 5 20).eval
    ((BOp.add 12 12 21).eval ((BOp.add 12 3 3).eval ((BOp.const 21 2).eval
    ((BOp.const 20 1).eval σ)))))))))))) with hτ1
  have t20 : τ1 20 = 1 := by simp [hτ1, BOp.eval, Function.update_apply]
  have t21 : τ1 21 = 2 := by simp [hτ1, BOp.eval, Function.update_apply]
  have t14 : τ1 14 = 1 := by simp [hτ1, BOp.eval, Function.update_apply]
  have t23 : τ1 23 = 1 := by simp [hτ1, BOp.eval, Function.update_apply]
  have t12 : τ1 12 = ((beta I : ℕ) : ℤ) := by
    simp [hτ1, BOp.eval, Function.update_apply, h3, beta]; ring
  have t13 : τ1 13 = ((Tn I : ℕ) : ℤ) := by
    simp [hτ1, BOp.eval, Function.update_apply, h4, h5, Tn]
  have t22 : τ1 22 = ((Zexp I : ℕ) : ℤ) := by
    simp [hτ1, BOp.eval, Function.update_apply, h3, h4, h5, Zexp]; ring
  have tfr : ∀ r, r ≠ 12 → r ≠ 13 → r ≠ 14 → r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 →
      τ1 r = σ r := by
    intro r a1 a2 a3 a4 a5 a6 a7
    simp [hτ1, BOp.eval, Function.update_apply, a1, a2, a3, a4, a5, a6, a7]
  have E1 : ∀ {t : Stmt} {σ' : Store} {c : ℕ}, Exec t τ1 σ' c →
      Exec (Stmt.seq (O (.const 20 1)) (Stmt.seq (O (.const 21 2)) (Stmt.seq (O (.add 12 3 3)) (Stmt.seq (O (.add 12 12 21)) (Stmt.seq (O (.add 22 5 20)) (Stmt.seq (O (.mul 13 4 22)) (Stmt.seq (O (.const 23 3)) (Stmt.seq (O (.add 22 5 23)) (Stmt.seq (O (.mul 22 22 3)) (Stmt.seq (O (.mul 22 22 4)) (Stmt.seq (O (.add 22 22 20)) (Stmt.seq (O (.const 14 1)) (Stmt.seq (O (.const 23 1)) t))))))))))))) σ σ' (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (c)))))))))))))) := fun h =>
    exec_op_seq (exec_op_seq (exec_op_seq (exec_op_seq (exec_op_seq (exec_op_seq (exec_op_seq (exec_op_seq (exec_op_seq (exec_op_seq (exec_op_seq (exec_op_seq (exec_op_seq (h)))))))))))))
  clear_value τ1
  clear hτ1
  obtain ⟨τ2, c1, e1, b14, bfr, bc1⟩ := powCore_spec (p := 14) (j := 23) (a := 21) (e := 22)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) τ1 t20
    t14 t23 (by rw [t22]; positivity)
  rw [t22, Int.toNat_natCast, t21] at b14
  rw [t22, Int.toNat_natCast] at bc1
  set τ3 := (BOp.sub 27 13 20).eval ((BOp.const 25 0).eval ((BOp.copy 24 14).eval τ2)) with hτ3
  have u2 : ∀ r, r ≠ 14 → r ≠ 23 → τ2 r = σ r ∨ r = 12 ∨ r = 13 ∨ r = 20 ∨ r = 21 ∨ r = 22 := by
    intro r a b
    by_cases r = 12 ∨ r = 13 ∨ r = 20 ∨ r = 21 ∨ r = 22
    · right; omega
    · left; rw [bfr r a b]; exact tfr r (by omega) (by omega) a (by omega) (by omega) (by omega) b
  have s20 : τ3 20 = 1 := by
    simp [hτ3, BOp.eval, Function.update_apply]; rw [bfr 20 (by decide) (by decide), t20]
  have s12 : τ3 12 = ((beta I : ℕ) : ℤ) := by
    simp [hτ3, BOp.eval, Function.update_apply]; rw [bfr 12 (by decide) (by decide), t12]
  have s13 : τ3 13 = ((Tn I : ℕ) : ℤ) := by
    simp [hτ3, BOp.eval, Function.update_apply]; rw [bfr 13 (by decide) (by decide), t13]
  have s14 : τ3 14 = ((Bv I : ℕ) : ℤ) := by
    simp [hτ3, BOp.eval, Function.update_apply]; rw [b14, Bv]; push_cast; rfl
  have s24 : τ3 24 = ((Xv I 0 : ℕ) : ℤ) := by
    simp [hτ3, BOp.eval, Function.update_apply]; rw [b14, Xv, Bv]; push_cast; simp
  have s25 : τ3 25 = 0 := by simp [hτ3, BOp.eval, Function.update_apply]
  have s27 : τ3 27 = ((Tn I : ℕ) : ℤ) - 1 := by
    simp [hτ3, BOp.eval, Function.update_apply]
    rw [bfr 13 (by decide) (by decide), bfr 20 (by decide) (by decide), t13, t20]
  have s11 : τ3 11 = ((XA I : ℕ) : ℤ) := by
    simp [hτ3, BOp.eval, Function.update_apply]
    rw [bfr 11 (by decide) (by decide), tfr 11 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), h11]
  have sfr : ∀ r, r ≠ 12 → r ≠ 13 → r ≠ 14 → r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 →
      r ≠ 25 → r ≠ 27 → τ3 r = σ r := by
    intro r a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    simp [hτ3, BOp.eval, Function.update_apply, a8, a9, a10]
    rw [bfr r a3 a7, tfr r a1 a2 a3 a4 a5 a6 a7]
  have E3 : ∀ {t : Stmt} {σ' : Store} {c : ℕ}, Exec t τ3 σ' c →
      Exec (Stmt.seq (O (.copy 24 14)) (Stmt.seq (O (.const 25 0)) (Stmt.seq (O (.sub 27 13 20)) t)))
        τ2 σ' (1 + (1 + (1 + c))) := fun h => exec_op_seq (exec_op_seq (exec_op_seq h))
  clear_value τ3
  clear hτ3
  let Inv : ℕ → Store → Prop := fun k ρ =>
    ρ 25 = (k : ℤ) ∧ ρ 24 = ((Xv I k : ℕ) : ℤ) ∧ (∀ idx < k, ρ (XA I + idx) = ((Xv I idx : ℕ) : ℤ)) ∧
      (∀ r, (r ≤ 23 ∨ r = 27 ∨ (41 ≤ r ∧ r < XA I)) → ρ r = τ3 r)
  have hcond : ∀ k ρ, Inv k ρ → (ρ 25 ≤ ρ 27 ↔ k < Tn I) := by
    rintro k ρ ⟨a, -, -, d⟩
    rw [a, d 27 (by omega), s27]; omega
  have hstep : ∀ k < Tn I, ∀ ρ, Inv k ρ → ∃ ρ' c,
      Exec (seqL [O (.add 28 11 25), O (.store 28 24), powLoop 29 30 24 12, O (.copy 24 29),
        O (.add 25 25 20)]) ρ ρ' c ∧ Inv (k + 1) ρ' ∧ c ≤ 8 * I.nU + 38 := by
    rintro k - ρ ⟨a, b, c, d⟩
    have r20 : ρ 20 = 1 := by rw [d 20 (by omega), s20]
    have r12 : ρ 12 = ((beta I : ℕ) : ℤ) := by rw [d 12 (by omega), s12]
    have r11 : ρ 11 = ((XA I : ℕ) : ℤ) := by rw [d 11 (by omega), s11]
    set ρ2 := (BOp.store 28 24).eval ((BOp.add 28 11 25).eval ρ) with hρ2
    have addr : (ρ 11 + ρ 25).toNat = XA I + k := by
      rw [r11, a]; push_cast; omega
    have q : ∀ r, r ≠ 28 → r ≠ XA I + k → ρ2 r = ρ r := by
      intro r h1 h2
      simp only [hρ2, BOp.eval, Function.update_self, addr]
      rw [Function.update_apply, if_neg h2, Function.update_apply, if_neg h1]
    have q2 : ρ2 (XA I + k) = ((Xv I k : ℕ) : ℤ) := by
      simp only [hρ2, BOp.eval, Function.update_self, addr]
      rw [Function.update_apply, if_neg (by omega), b]
    have Er : ∀ {t : Stmt} {σ' : Store} {c : ℕ}, Exec t ρ2 σ' c →
        Exec (Stmt.seq (O (.add 28 11 25)) (Stmt.seq (O (.store 28 24)) t)) ρ σ' (1 + (1 + c)) :=
      fun h => exec_op_seq (exec_op_seq h)
    clear_value ρ2
    have q20 : ρ2 20 = 1 := by rw [q 20 (by omega) (by omega), r20]
    have q12 : ρ2 12 = ((beta I : ℕ) : ℤ) := by rw [q 12 (by omega) (by omega), r12]
    have q24 : ρ2 24 = ((Xv I k : ℕ) : ℤ) := by rw [q 24 (by omega) (by omega), b]
    obtain ⟨ρ3, c3, e3, p29, pfr, pc⟩ := powLoop_spec (p := 29) (j := 30) (a := 24) (e := 12)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ2 q20
      (by rw [q12]; positivity)
    rw [q24, q12, Int.toNat_natCast] at p29
    rw [q12, Int.toNat_natCast] at pc
    set ρ5 := (BOp.add 25 25 20).eval ((BOp.copy 24 29).eval ρ3) with hρ5
    have w : ∀ r, r ≠ 24 → r ≠ 25 → ρ5 r = ρ3 r := by
      intro r h1 h2; simp [hρ5, BOp.eval, Function.update_apply, h1, h2]
    refine ⟨ρ5, 1 + (1 + (c3 + (1 + (1 + 0)))), ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [seqL, List.foldr]
      exact Er (.seq e3 (exec_op_seq (exec_op_seq (.skip _))))
    · simp [hρ5, BOp.eval, Function.update_apply]
      rw [pfr 25 (by decide) (by decide), pfr 20 (by decide) (by decide), q 25 (by omega) (by omega),
        q20, a]
      all_goals (push_cast; ring)
    · simp [hρ5, BOp.eval, Function.update_apply]
      rw [p29, Xv_succ]
      all_goals (push_cast; ring)
    · intro idx hidx
      rw [w _ (by omega) (by omega), pfr _ (by omega) (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hidx with h | h
      · rw [q _ (by omega) (by omega), c idx h]
      · subst h; exact q2
    · intro r hr
      have : r ≠ 24 ∧ r ≠ 25 ∧ r ≠ 29 ∧ r ≠ 30 ∧ r ≠ 28 ∧ r ≠ XA I + k := by omega
      rw [w r this.1 this.2.1, pfr r this.2.2.1 this.2.2.2.1, q r this.2.2.2.2.1 this.2.2.2.2.2,
        d r hr]
    · have : beta I = 2 * I.nU + 2 := rfl
      omega
  obtain ⟨ρf, c2, e2, ⟨-, -, fX, ffr⟩, bc2⟩ := loop_rule (a := 25) (b := 27)
    (s := seqL [O (.add 28 11 25), O (.store 28 24), powLoop 29 30 24 12, O (.copy 24 29),
        O (.add 25 25 20)]) Inv (Tn I) (8 * I.nU + 38) hcond hstep τ3
    ⟨s25.trans (by simp), s24, fun idx h => absurd h (Nat.not_lt_zero _), fun r _ => rfl⟩
  have fin : ∀ r, r ≤ 11 ∨ (41 ≤ r ∧ r < XA I) → ρf r = σ r := by
    intro r hr
    rw [ffr r (by omega), sfr r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)]
  obtain ⟨cc, ex, hcc⟩ : ∃ cc, Exec xphase σ ρf cc ∧ cc ≤ 16 + c1 + c2 := by
    refine ⟨1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (c1 + (1 + (1 + (1 + (c2 + 0))))))))))))))))), ?_, le_of_eq (by ring)⟩
    · simp only [seqL, List.foldr] at e1 e2
      simp only [xphase, seqL, List.foldr]
      exact E1 (.seq e1 (E3 (.seq e2 (.skip _))))
  refine ⟨ρf, cc, ex, ?_, ?_⟩
  swap
  · unfold cost2
    have : Zexp I = I.k * I.nU * (I.nC + 3) + 1 := rfl
    have : Tn I * (8 * I.nU + 38 + 2) = Tn I * (8 * I.nU + 40) := by ring
    omega
  unfold St3 St2
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, fX⟩
  · intro j hj
    have hb := Base_ge I
    rw [fin _ (Or.inr ⟨by omega, by unfold XA; omega⟩)]; exact hInp j hj
  · rw [fin 1 (by omega), h1]
  · rw [fin 2 (by omega), h2]
  · rw [fin 3 (by omega), h3]
  · rw [fin 4 (by omega), h4]
  · rw [fin 5 (by omega), h5]
  · rw [fin 6 (by omega), h6]
  · rw [fin 7 (by omega), h7]
  · rw [fin 8 (by omega), h8]
  · rw [fin 9 (by omega), h9]
  · rw [fin 10 (by omega), h10]
  · rw [fin 11 (by omega), h11]
  · rw [ffr 12 (by omega), s12]
  · rw [ffr 13 (by omega), s13]
  · rw [ffr 14 (by omega), s14]
end FourBlockIP.FPT.T13
end
section
namespace FourBlockIP.FPT.T13.PC
open FourBlockIP.FPT FourBlockIP.FPT.T13 FourBlockIP.FPT.Supplement
def dst : BOp → Option ℕ
  | .const d _ => some d
  | .copy d _ => some d
  | .add d _ _ => some d
  | .sub d _ _ => some d
  | .mul d _ _ => some d
  | .div d _ _ => some d
  | .mod d _ _ => some d
  | .load d _ => some d
  | .store _ _ => none
def wr (lo hi : ℕ) : Stmt → Bool
  | .skip => true
  | .op o => match dst o with
    | some d => decide (lo ≤ d) && decide (d ≤ hi)
    | none => false
  | .seq s t => wr lo hi s && wr lo hi t
  | .ite _ _ s t => wr lo hi s && wr lo hi t
  | .loop _ _ s => wr lo hi s
theorem eval_frame (o : BOp) (lo hi : ℕ) (h : wr lo hi (.op o) = true) (σ : Store) (i : ℕ)
    (hi' : i < lo ∨ hi < i) : o.eval σ i = σ i := by
  cases o <;> simp [wr, dst] at h <;> simp only [BOp.eval] <;>
    exact Function.update_of_ne (by omega) _ _
theorem exec_frame {s : Stmt} {σ σ' : Store} {c : ℕ} (e : Exec s σ σ' c) (lo hi : ℕ)
    (h : wr lo hi s = true) : ∀ i, (i < lo ∨ hi < i) → σ' i = σ i := by
  induction e with
  | skip => intro i _; rfl
  | op o σ => intro i hi'; exact eval_frame o lo hi h σ i hi'
  | seq _ _ ih1 ih2 =>
    simp only [wr, Bool.and_eq_true] at h
    intro i hi'; rw [ih2 h.2 i hi', ih1 h.1 i hi']
  | iteT _ _ ih => simp only [wr, Bool.and_eq_true] at h; exact ih h.1
  | iteF _ _ ih => simp only [wr, Bool.and_eq_true] at h; exact ih h.2
  | loopF _ => intro i _; rfl
  | loopT _ _ _ ih1 ih2 =>
    intro i hi'; rw [ih2 h i hi', ih1 h i hi']
def run (l : List BOp) (σ : Store) : Store := l.foldl (fun τ o => o.eval τ) σ
theorem run_ops (l : List BOp) (rest : List Stmt) {σ σ' : Store} {c : ℕ}
    (h : Exec (seqL rest) (run l σ) σ' c) : Exec (seqL (l.map O ++ rest)) σ σ' (l.length + c) := by
  induction l generalizing σ with
  | nil => simpa [run] using h
  | cons o l ih =>
    have := Exec.seq (Exec.op o σ) (ih (σ := o.eval σ) h)
    rw [show (o :: l).length + c = 1 + (l.length + c) by simp; omega]
    exact this
theorem exec_ops (l : List BOp) (σ : Store) : Exec (seqL (l.map O)) σ (run l σ) l.length := by
  have := run_ops l [] (Exec.skip (run l σ))
  simpa using this
theorem run_append (l1 l2 : List BOp) (σ : Store) : run (l1 ++ l2) σ = run l2 (run l1 σ) := by
  simp [run, List.foldl_append]
theorem run_frame (l : List BOp) (σ : Store) (i : ℕ) (h : ∀ o ∈ l, ∃ d, dst o = some d ∧ d ≠ i) :
    run l σ i = σ i := by
  induction l generalizing σ with
  | nil => rfl
  | cons o l ih =>
    simp only [run, List.foldl] at ih ⊢
    rw [ih (o.eval σ) (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))]
    obtain ⟨d, hd, hne⟩ := h o (by simp)
    cases o <;> simp [dst] at hd <;> simp only [BOp.eval] <;> subst hd <;>
      exact Function.update_of_ne (Ne.symm hne) _ _
theorem pow_exec (p j a e : ℕ) (hpj : p ≠ j) (hpa : p ≠ a) (hpe : p ≠ e) (hja : j ≠ a) (hje : j ≠ e)
    (hp20 : p ≠ 20) (hj20 : j ≠ 20) (ρ : Store) (n : ℕ) (h20 : ρ 20 = 1) (he : ρ e = n) :
    ∃ ρ' c, Exec (powLoop p j a e) ρ ρ' c ∧ ρ' p = ρ a ^ n ∧
      (∀ i, i ≠ p → i ≠ j → ρ' i = ρ i) ∧ c ≤ 4 * n + 4 := by
  let ρ0 := Function.update (Function.update ρ p 1) j 1
  have e0 : Exec (seqL [O (.const p 1), O (.const j 1)]) ρ ρ0 2 := exec_ops [.const p 1, .const j 1] ρ
  let Inv : ℕ → Store → Prop := fun t τ =>
    τ p = ρ a ^ t ∧ τ j = (t : ℤ) + 1 ∧ ∀ i, i ≠ p → i ≠ j → τ i = ρ i
  have hInv0 : Inv 0 ρ0 := by
    refine ⟨?_, ?_, ?_⟩
    · simp [ρ0, Function.update_of_ne hpj]
    · simp [ρ0]
    · intro i h1 h2; simp [ρ0, Function.update_of_ne h1, Function.update_of_ne h2]
  obtain ⟨ρ', c, eL, hI, hc⟩ := loop_rule (a := j) (b := e)
    (s := seqL [O (.mul p p a), O (.add j j 20)]) Inv n 2
    (fun t τ h => by
      rw [h.2.1, h.2.2 e (Ne.symm hpe) (Ne.symm hje), he]; omega)
    (fun t _ τ h => by
      refine ⟨_, _, exec_ops [.mul p p a, .add j j 20] τ, ?_, le_rfl⟩
      obtain ⟨h1, h2, h3⟩ := h
      refine ⟨?_, ?_, ?_⟩
      · simp only [run, List.foldl, BOp.eval]
        rw [Function.update_of_ne hpj, Function.update_self, h1, h3 a (Ne.symm hpa) (Ne.symm hja),
          pow_succ]
      · simp only [run, List.foldl, BOp.eval]
        rw [Function.update_self, Function.update_of_ne (Ne.symm hpj), h2,
          Function.update_of_ne (Ne.symm hp20), h3 20 (Ne.symm hp20) (Ne.symm hj20), h20]; push_cast; ring
      · intro i h1' h2'
        simp only [run, List.foldl, BOp.eval]
        rw [Function.update_of_ne h2', Function.update_of_ne h1', h3 i h1' h2'])
    ρ0 hInv0
  refine ⟨ρ', 2 + (c + 0), ?_, hI.1, hI.2.2, by nlinarith⟩
  show Exec (Stmt.seq (O (.const p 1)) (Stmt.seq (O (.const j 1)) (Stmt.seq (.loop j e _) .skip))) _ _ _
  have := Exec.seq e0 (Exec.seq eL (Exec.skip ρ'))
  exact (by
    have h2 : ∀ s t u : Stmt, ∀ {c₁ c₂ : ℕ} {x y z : Store}, Exec (seqL [s, t]) x y c₁ → Exec u y z c₂ →
        Exec (Stmt.seq s (Stmt.seq t u)) x z (c₁ + c₂) := by
      intro s t u c₁ c₂ x y z h1 h2
      cases h1 with
      | seq a b =>
        cases b with
        | seq b1 b2 =>
          cases b2
          have := Exec.seq a (Exec.seq b1 h2)
          simpa [Nat.add_assoc] using this
    exact h2 _ _ _ e0 (Exec.seq eL (Exec.skip ρ')))
variable (I : FairMatchingInstance)
def T (u k : ℕ) : ℕ :=
  if h : u < I.nU ∧ k < I.k then
    (if I.adj ⟨u, h.1⟩ ⟨k, h.2⟩ = true then
      Xv I (k * I.nC + (I.col ⟨u, h.1⟩).val) * Xv I (I.k * I.nC + k) else 0)
  else 0
def S (u : ℕ) : ℕ := ∑ k ∈ Finset.range I.k, T I u k
theorem Pv_eq : Pv I = ∏ u ∈ Finset.range I.nU, S I u := by
  rw [Finset.prod_range]
  unfold Pv S
  refine Finset.prod_congr rfl (fun u _ => ?_)
  rw [Finset.sum_range, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  simp [T, u.2, v.2]
theorem XA_ge : 768 ≤ XA I := by have := Base_ge I; unfold XA; omega
theorem colBase_ge : 767 ≤ colBase I := by have := Base_ge I; unfold colBase; omega
theorem adjBase_ge : 767 ≤ adjBase I := by have := colBase_ge I; unfold adjBase; omega
theorem St3_frame {σ0 σ : Store} (h : St3 I σ0) (hf : ∀ i, (i < 15 ∨ 40 < i) → σ i = σ0 i) :
    St3 I σ := by
  obtain ⟨⟨hInp, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, h12, h13, h14, hX⟩ := h
  have hB := Base_ge I
  have hXA := XA_ge I
  refine ⟨⟨fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, fun idx hi => ?_⟩
  · rw [hf _ (by omega)]; exact hInp j hj
  all_goals first
    | (rw [hf _ (by omega)]; assumption)
    | (rw [hf _ (by omega)]; exact hX idx hi)
theorem mem_adj {σ0 : Store} (h : St3 I σ0) (u k : ℕ) (hu : u < I.nU) (hk : k < I.k) :
    σ0 (adjBase I + 1 + (u * I.k + k)) = if I.adj ⟨u, hu⟩ ⟨k, hk⟩ then 1 else 0 := by
  have hl := encode_length I
  have : u * I.k + k < I.nU * I.k := by nlinarith
  have e := h.1.1 (6 + I.nC + I.nU + (u * I.k + k)) (by unfold Ln at hl ⊢; omega)
  rw [show adjBase I + 1 + (u * I.k + k) = Base I + 1 + (6 + I.nC + I.nU + (u * I.k + k)) by
    unfold adjBase colBase; omega, e]
  exact encode_adj I ⟨u, hu⟩ ⟨k, hk⟩
theorem mem_col {σ0 : Store} (h : St3 I σ0) (u : ℕ) (hu : u < I.nU) :
    σ0 (colBase I + 1 + u) = ((I.col ⟨u, hu⟩ : ℕ) : ℤ) := by
  have hl := encode_length I
  have e := h.1.1 (6 + I.nC + u) (by unfold Ln at hl ⊢; omega)
  rw [show colBase I + 1 + u = Base I + 1 + (6 + I.nC + u) by unfold colBase; omega, e]
  exact encode_col I ⟨u, hu⟩
def brP : List BOp := [.add 38 9 20, .add 38 38 31, .load 38 38,
  .mul 39 34 5, .add 39 39 38, .add 39 39 11, .load 39 39,
  .mul 40 4 5, .add 40 40 34, .add 40 40 11, .load 40 40,
  .mul 39 39 40, .add 33 33 39]
def preP : List BOp := [.mul 36 31 4, .add 36 36 34, .add 36 36 10, .add 36 36 20, .load 37 36]
def bodyIn : Stmt := seqL [
      O (.mul 36 31 4), O (.add 36 36 34), O (.add 36 36 10), O (.add 36 36 20),
      O (.load 37 36),
      .ite 20 37 (seqL [
        O (.add 38 9 20), O (.add 38 38 31), O (.load 38 38),
        O (.mul 39 34 5), O (.add 39 39 38), O (.add 39 39 11), O (.load 39 39),
        O (.mul 40 4 5), O (.add 40 40 34), O (.add 40 40 11), O (.load 40 40),
        O (.mul 39 39 40), O (.add 33 33 39)]) .skip,
      O (.add 34 34 20)]
theorem inner_step {σ0 : Store} (h : St3 I σ0) (k j : ℕ) (hk : k < I.nU) (hj : j < I.k) (ρ : Store)
    (hmem : ∀ a, 40 < a → ρ a = σ0 a) (h4 : ρ 4 = I.k) (h5 : ρ 5 = I.nC) (h9 : ρ 9 = colBase I)
    (h10 : ρ 10 = adjBase I) (h11 : ρ 11 = XA I) (h20 : ρ 20 = 1) (h31 : ρ 31 = k) (h34 : ρ 34 = j) :
    ∃ ρ' c, Exec bodyIn ρ ρ' c ∧ (∀ i, (i < 33 ∨ 40 < i) → ρ' i = ρ i) ∧ ρ' 34 = j + 1 ∧
      ρ' 35 = ρ 35 ∧ ρ' 33 = ρ 33 + T I k j ∧ c ≤ 20 := by
  have hcb := colBase_ge I
  have hab := adjBase_ge I
  have hxa := XA_ge I
  have hkK : (0:ℤ) ≤ (k:ℤ) * I.k := by positivity
  have hjC : (0:ℤ) ≤ (j:ℤ) * I.nC := by positivity
  have hKC : (0:ℤ) ≤ (I.k:ℤ) * I.nC := by positivity
  obtain ⟨ρ5, hρ5⟩ : ∃ ρ5, ρ5 = run preP ρ := ⟨_, rfl⟩
  have hf5 : ∀ i, i ≠ 36 → i ≠ 37 → ρ5 i = ρ i := by
    intro i a b; subst hρ5
    simp (disch := omega) only [run, preP, List.foldl, BOp.eval, Function.update_of_ne]
  have w5 : ρ5 37 = if I.adj ⟨k, hk⟩ ⟨j, hj⟩ then 1 else 0 := by
    subst hρ5
    simp (disch := omega) only [run, preP, List.foldl, BOp.eval, Function.update_of_ne,
      Function.update_self, h31, h4, h34, h10, h20]
    rw [show ((k:ℤ) * I.k + j + (adjBase I : ℤ) + 1).toNat = adjBase I + 1 + (k * I.k + j) by
      omega, hmem _ (by omega), mem_adj I h]
  have g4 : ρ5 4 = I.k := by rw [hf5 4 (by omega) (by omega), h4]
  have g5 : ρ5 5 = I.nC := by rw [hf5 5 (by omega) (by omega), h5]
  have g9 : ρ5 9 = colBase I := by rw [hf5 9 (by omega) (by omega), h9]
  have g11 : ρ5 11 = XA I := by rw [hf5 11 (by omega) (by omega), h11]
  have g20 : ρ5 20 = 1 := by rw [hf5 20 (by omega) (by omega), h20]
  have g31 : ρ5 31 = k := by rw [hf5 31 (by omega) (by omega), h31]
  have g34 : ρ5 34 = j := by rw [hf5 34 (by omega) (by omega), h34]
  have hX := h.2.2.2.2
  by_cases hadj : I.adj ⟨k, hk⟩ ⟨j, hj⟩ = true
  · have c1 : ρ5 ((colBase I : ℤ) + 1 + k).toNat = ((I.col ⟨k, hk⟩ : ℕ) : ℤ) := by
      rw [show ((colBase I : ℤ) + 1 + k).toNat = colBase I + 1 + k by omega,
        hf5 _ (by omega) (by omega), hmem _ (by omega), mem_col I h]
    have hc := (I.col ⟨k, hk⟩).2
    have hidx1 : j * I.nC + (I.col ⟨k, hk⟩ : ℕ) < Tn I := by
      unfold Tn; nlinarith
    have hidx2 : I.k * I.nC + j < Tn I := by unfold Tn; nlinarith
    have x1 : ρ5 ((j:ℤ) * I.nC + ((I.col ⟨k, hk⟩ : ℕ) : ℤ) + (XA I : ℤ)).toNat =
        (Xv I (j * I.nC + (I.col ⟨k, hk⟩ : ℕ)) : ℤ) := by
      rw [show ((j:ℤ) * I.nC + ((I.col ⟨k, hk⟩ : ℕ) : ℤ) + (XA I : ℤ)).toNat =
        XA I + (j * I.nC + (I.col ⟨k, hk⟩ : ℕ)) by omega,
        hf5 _ (by omega) (by omega), hmem _ (by omega), hX _ hidx1]
    have x2 : ρ5 ((I.k:ℤ) * I.nC + j + (XA I : ℤ)).toNat = (Xv I (I.k * I.nC + j) : ℤ) := by
      rw [show ((I.k:ℤ) * I.nC + j + (XA I : ℤ)).toNat = XA I + (I.k * I.nC + j) by omega,
        hf5 _ (by omega) (by omega), hmem _ (by omega), hX _ hidx2]
    have hfb : ∀ i, i ≠ 33 → i ≠ 38 → i ≠ 39 → i ≠ 40 → run brP ρ5 i = ρ5 i := by
      intro i a b c d
      apply run_frame
      intro o ho
      simp only [brP, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [dst, Option.some.injEq, exists_eq_left'] <;> omega
    have v33 : run brP ρ5 33 = ρ5 33 + (Xv I (j * I.nC + (I.col ⟨k, hk⟩ : ℕ)) : ℤ) *
        (Xv I (I.k * I.nC + j) : ℤ) := by
      rw [show brP = [.add 38 9 20, .add 38 38 31, .load 38 38] ++
        ([.mul 39 34 5, .add 39 39 38, .add 39 39 11, .load 39 39] ++
        ([.mul 40 4 5, .add 40 40 34, .add 40 40 11, .load 40 40] ++
        [.mul 39 39 40, .add 33 33 39])) from rfl, run_append, run_append, run_append]
      obtain ⟨τ1, h1⟩ : ∃ τ, τ = run [.add 38 9 20, .add 38 38 31, .load 38 38] ρ5 := ⟨_, rfl⟩
      have t1 : τ1 38 = ((I.col ⟨k, hk⟩ : ℕ) : ℤ) := by
        subst h1
        simp (disch := omega) only [run, List.foldl, BOp.eval, Function.update_of_ne,
          Function.update_self, g9, g20, g31, c1]
      have f1 : ∀ i, i ≠ 38 → τ1 i = ρ5 i := by
        intro i hi; subst h1
        simp (disch := omega) only [run, List.foldl, BOp.eval, Function.update_of_ne]
      rw [← h1]
      obtain ⟨τ2, h2⟩ : ∃ τ, τ = run [.mul 39 34 5, .add 39 39 38, .add 39 39 11, .load 39 39] τ1 :=
        ⟨_, rfl⟩
      have t2 : τ2 39 = (Xv I (j * I.nC + (I.col ⟨k, hk⟩ : ℕ)) : ℤ) := by
        have a34 := f1 34 (by omega); have a5 := f1 5 (by omega); have a11 := f1 11 (by omega)
        rw [g34] at a34; rw [g5] at a5; rw [g11] at a11
        have hcol : (0:ℤ) ≤ ((I.col ⟨k, hk⟩ : ℕ) : ℤ) := by positivity
        subst h2
        simp (disch := omega) only [run, List.foldl, BOp.eval, Function.update_of_ne,
          Function.update_self, a34, a5, a11, t1]
        rw [f1 _ (by omega), x1]
      have f2 : ∀ i, i ≠ 39 → τ2 i = τ1 i := by
        intro i hi; subst h2
        simp (disch := omega) only [run, List.foldl, BOp.eval, Function.update_of_ne]
      rw [← h2]
      obtain ⟨τ3, h3⟩ : ∃ τ, τ = run [.mul 40 4 5, .add 40 40 34, .add 40 40 11, .load 40 40] τ2 :=
        ⟨_, rfl⟩
      have t3 : τ3 40 = (Xv I (I.k * I.nC + j) : ℤ) := by
        have a34 := f1 34 (by omega); have a5 := f1 5 (by omega); have a11 := f1 11 (by omega)
        have a4 := f1 4 (by omega)
        rw [g34] at a34; rw [g5] at a5; rw [g11] at a11; rw [g4] at a4
        rw [← f2 34 (by omega)] at a34; rw [← f2 5 (by omega)] at a5
        rw [← f2 11 (by omega)] at a11; rw [← f2 4 (by omega)] at a4
        subst h3
        simp (disch := omega) only [run, List.foldl, BOp.eval, Function.update_of_ne,
          Function.update_self, a34, a5, a11, a4]
        rw [f2 _ (by omega), f1 _ (by omega), x2]
      have f3 : ∀ i, i ≠ 40 → τ3 i = τ2 i := by
        intro i hi; subst h3
        simp (disch := omega) only [run, List.foldl, BOp.eval, Function.update_of_ne]
      rw [← h3]
      simp (disch := omega) only [run, List.foldl, BOp.eval, Function.update_of_ne,
          Function.update_self]
      rw [t3, f3 39 (by omega), t2, f3 33 (by omega), f2 33 (by omega), f1 33 (by omega)]
    refine ⟨(BOp.add 34 34 20).eval (run brP ρ5), preP.length + ((brP.length + 1) + (1 + 0)),
      ?_, ?_, ?_, ?_, ?_, by simp [preP, brP]⟩
    · have hc : ρ5 20 ≤ ρ5 37 := by rw [g20, w5, if_pos hadj]
      subst hρ5
      exact run_ops preP [.ite 20 37 (seqL (brP.map O)) .skip, O (.add 34 34 20)] (Exec.seq (Exec.iteT hc (exec_ops brP _))
        (Exec.seq (Exec.op _ _) (Exec.skip _)))
    · intro i hi
      simp only [BOp.eval]
      rw [Function.update_of_ne (by omega), hfb i (by omega) (by omega) (by omega) (by omega),
        hf5 i (by omega) (by omega)]
    · simp only [BOp.eval]
      rw [Function.update_self, hfb 34 (by omega) (by omega) (by omega) (by omega),
        hfb 20 (by omega) (by omega) (by omega) (by omega), g34, g20]
    · simp only [BOp.eval]
      rw [Function.update_of_ne (by omega), hfb 35 (by omega) (by omega) (by omega) (by omega),
        hf5 35 (by omega) (by omega)]
    · simp only [BOp.eval]
      rw [Function.update_of_ne (by omega), v33, hf5 33 (by omega) (by omega)]
      simp [T, hk, hj, hadj]
  · refine ⟨(BOp.add 34 34 20).eval ρ5, preP.length + ((0 + 2) + (1 + 0)), ?_, ?_, ?_, ?_, ?_,
      by simp [preP]⟩
    · have hc : ¬ ρ5 20 ≤ ρ5 37 := by rw [g20, w5, if_neg hadj]; omega
      subst hρ5
      exact run_ops preP [.ite 20 37 (seqL (brP.map O)) .skip, O (.add 34 34 20)] (Exec.seq (Exec.iteF hc
        (Exec.skip _)) (Exec.seq (Exec.op _ _) (Exec.skip _)))
    · intro i hi
      simp only [BOp.eval]
      rw [Function.update_of_ne (by omega), hf5 i (by omega) (by omega)]
    · simp only [BOp.eval]
      rw [Function.update_self, g34, g20]
    · simp only [BOp.eval]
      rw [Function.update_of_ne (by omega), hf5 35 (by omega) (by omega)]
    · simp only [BOp.eval]
      rw [Function.update_of_ne (by omega), hf5 33 (by omega) (by omega)]
      simp [T, hk, hj, hadj]
def bodyOut : Stmt := seqL [
    O (.const 33 0), O (.const 34 0), O (.sub 35 4 20), .loop 34 35 bodyIn,
    O (.mul 15 15 33), O (.add 31 31 20)]
theorem outer_step {σ0 : Store} (h : St3 I σ0) (k : ℕ) (hk : k < I.nU) (σ : Store)
    (hf : ∀ i, (i < 15 ∨ 40 < i) → σ i = σ0 i) (h20 : σ 20 = 1) (h31 : σ 31 = k) :
    ∃ σ' c, Exec bodyOut σ σ' c ∧ (∀ i, (i < 15 ∨ 40 < i) → σ' i = σ0 i) ∧ σ' 20 = 1 ∧
      σ' 31 = k + 1 ∧ σ' 32 = σ 32 ∧ σ' 15 = σ 15 * (S I k : ℤ) ∧ c ≤ 22 * I.k + 7 := by
  obtain ⟨⟨_, _, _, _, h4, h5, _, _, _, h9, h10, h11⟩, _, _, _, _⟩ := h
  obtain ⟨σs, hs⟩ : ∃ τ, τ = run [.const 33 0, .const 34 0, .sub 35 4 20] σ := ⟨_, rfl⟩
  have fs : ∀ i, i ≠ 33 → i ≠ 34 → i ≠ 35 → σs i = σ i := by
    intro i a b c; subst hs
    simp (disch := omega) only [run, List.foldl, BOp.eval, Function.update_of_ne]
  have s33 : σs 33 = 0 := by
    subst hs; simp (disch := omega) only [run, List.foldl, BOp.eval, Function.update_of_ne,
      Function.update_self]
  have s34 : σs 34 = 0 := by
    subst hs; simp (disch := omega) only [run, List.foldl, BOp.eval, Function.update_of_ne,
      Function.update_self]
  have s35 : σs 35 = (I.k : ℤ) - 1 := by
    subst hs; simp (disch := omega) only [run, List.foldl, BOp.eval, Function.update_of_ne,
      Function.update_self]
    rw [hf 4 (by omega), h4, h20]
  let Inv : ℕ → Store → Prop := fun j ρ => (∀ i, (i < 33 ∨ 40 < i) → ρ i = σs i) ∧ ρ 34 = j ∧
    ρ 35 = (I.k : ℤ) - 1 ∧ ρ 33 = ((∑ t ∈ Finset.range j, T I k t : ℕ) : ℤ)
  obtain ⟨ρK, cin, eIn, hI, hcin⟩ := loop_rule (a := 34) (b := 35) (s := bodyIn) Inv I.k 20
    (fun j ρ hρ => by rw [hρ.2.1, hρ.2.2.1]; omega)
    (fun j hj ρ hρ => by
      obtain ⟨hfr, r34, r35, r33⟩ := hρ
      have e : ∀ i, (i < 15 ∨ 40 < i) → ρ i = σ0 i := by
        intro i hi; rw [hfr i (by omega), fs i (by omega) (by omega) (by omega), hf i hi]
      have e2 : ∀ i, (15 ≤ i ∧ i < 33) → ρ i = σ i := by
        intro i hi; rw [hfr i (by omega), fs i (by omega) (by omega) (by omega)]
      obtain ⟨ρ', c, ex, f', r34', r35', r33', hc⟩ := inner_step I ⟨⟨‹_›, ‹_›, ‹_›, ‹_›, h4, h5, ‹_›, ‹_›,
        ‹_›, h9, h10, h11⟩, ‹_›, ‹_›, ‹_›, ‹_›⟩ k j hk hj ρ
        (fun a ha => e a (by omega)) (by rw [e 4 (by omega), h4]) (by rw [e 5 (by omega), h5])
        (by rw [e 9 (by omega), h9]) (by rw [e 10 (by omega), h10]) (by rw [e 11 (by omega), h11])
        (by rw [e2 20 (by omega), h20]) (by rw [e2 31 (by omega), h31]) r34
      refine ⟨ρ', c, ex, ⟨fun i hi => by rw [f' i hi, hfr i hi], by rw [r34']; push_cast; ring, by rw [r35', r35],
        by rw [r33', r33, Finset.sum_range_succ]; push_cast; ring⟩, hc⟩)
    σs ⟨fun i _ => rfl, s34, s35, by rw [s33]; simp⟩
  obtain ⟨hfK, k34, k35, k33⟩ := hI
  refine ⟨run [.mul 15 15 33, .add 31 31 20] ρK, 3 + (cin + 2), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · subst hs
    exact run_ops [.const 33 0, .const 34 0, .sub 35 4 20] [.loop 34 35 bodyIn, O (.mul 15 15 33),
      O (.add 31 31 20)] (Exec.seq eIn (exec_ops [.mul 15 15 33, .add 31 31 20] ρK))
  · intro i hi
    simp (disch := omega) only [run, List.foldl, BOp.eval, Function.update_of_ne]
    rw [hfK i (by omega), fs i (by omega) (by omega) (by omega), hf i hi]
  · simp (disch := omega) only [run, List.foldl, BOp.eval, Function.update_of_ne]
    rw [hfK 20 (by omega), fs 20 (by omega) (by omega) (by omega), h20]
  · simp (disch := omega) only [run, List.foldl, BOp.eval, Function.update_of_ne,
      Function.update_self]
    rw [hfK 20 (by omega), fs 20 (by omega) (by omega) (by omega), h20,
      hfK 31 (by omega), fs 31 (by omega) (by omega) (by omega), h31]
  · simp (disch := omega) only [run, List.foldl, BOp.eval, Function.update_of_ne]
    rw [hfK 32 (by omega), fs 32 (by omega) (by omega) (by omega)]
  · simp (disch := omega) only [run, List.foldl, BOp.eval, Function.update_of_ne,
      Function.update_self]
    rw [hfK 15 (by omega), fs 15 (by omega) (by omega) (by omega), k33]
    rfl
  · have : cin ≤ I.k * 22 + 2 := hcin
    omega
theorem pphase_main : Triple pphase (St3 I) (St4 I) (cost3 I) := by
  intro σ0 hS
  have hS' := hS
  obtain ⟨⟨_, _, _, h3, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩ := hS'
  obtain ⟨σa, ha⟩ : ∃ τ, τ = run [.const 20 1, .const 15 1, .const 31 0, .sub 32 3 20] σ0 :=
    ⟨_, rfl⟩
  let Inv : ℕ → Store → Prop := fun k σ => (∀ i, (i < 15 ∨ 40 < i) → σ i = σ0 i) ∧ σ 20 = 1 ∧
    σ 31 = k ∧ σ 32 = (I.nU : ℤ) - 1 ∧ σ 15 = ((∏ j ∈ Finset.range k, S I j : ℕ) : ℤ)
  have h0 : Inv 0 σa := by
    subst ha
    refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_⟩
    · simp (disch := omega) only [run, List.foldl, BOp.eval, Function.update_of_ne]
    all_goals simp (disch := omega) only [run, List.foldl, BOp.eval, Function.update_of_ne,
      Function.update_self]
    all_goals (try rw [h3])
    all_goals simp
  obtain ⟨σ', c, eL, hI, hc⟩ := loop_rule (a := 31) (b := 32) (s := bodyOut) Inv I.nU (22 * I.k + 7)
    (fun k σ hσ => by rw [hσ.2.2.1, hσ.2.2.2.1]; omega)
    (fun k hk σ hσ => by
      obtain ⟨hf, r20, r31, r32, r15⟩ := hσ
      obtain ⟨σ', c, ex, f', r20', r31', r32', r15', hc⟩ := outer_step I hS k hk σ hf r20 r31
      exact ⟨σ', c, ex, ⟨f', r20', r31', by rw [r32', r32], by
        rw [r15', r15, Finset.prod_range_succ]; push_cast; ring⟩, hc⟩)
    σa h0
  refine ⟨σ', 4 + (c + 0), ?_, ⟨St3_frame I hS hI.1, ?_⟩, ?_⟩
  · subst ha
    exact run_ops [.const 20 1, .const 15 1, .const 31 0, .sub 32 3 20] [.loop 31 32 bodyOut]
      (Exec.seq eL (Exec.skip _))
  · rw [hI.2.2.2.2, Pv_eq]
  · unfold cost3
    have : c ≤ I.nU * (22 * I.k + 7 + 2) + 2 := hc
    nlinarith
def bodyE : Stmt := seqL [
    O (.add 21 11 18), O (.load 22 21), powLoop 23 24 22 3,
    O (.mul 17 17 23), O (.add 18 18 20)]
theorem ephase_main : Triple ephase (St5 I) (Final I) (cost5 I) := by
  intro σ hS
  obtain ⟨⟨⟨⟨_, _, _, h3, _, _, _, _, _, _, _, h11⟩, _, h13, h14, hX⟩, h15⟩, h16⟩ := hS
  have hxa := XA_ge I
  obtain ⟨σa, ha⟩ : ∃ τ, τ = run [.const 20 1, .const 17 1, .const 18 0, .sub 19 13 20] σ :=
    ⟨_, rfl⟩
  let Inv : ℕ → Store → Prop := fun k ρ => (∀ i, (i < 17 ∨ 25 < i) → ρ i = σ i) ∧ ρ 20 = 1 ∧
    ρ 18 = k ∧ ρ 19 = (Tn I : ℤ) - 1 ∧ ρ 17 = ((∏ idx ∈ Finset.range k, Xv I idx ^ I.nU : ℕ) : ℤ)
  have h0 : Inv 0 σa := by
    subst ha
    refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_⟩
    · simp (disch := omega) only [run, List.foldl, BOp.eval, Function.update_of_ne]
    all_goals simp (disch := omega) only [run, List.foldl, BOp.eval, Function.update_of_ne,
      Function.update_self]
    all_goals (try rw [h13])
    all_goals simp
  obtain ⟨ρT, cL, eL, hI, hcL⟩ := loop_rule (a := 18) (b := 19) (s := bodyE) Inv (Tn I)
    (4 * I.nU + 8)
    (fun k ρ hρ => by rw [hρ.2.2.1, hρ.2.2.2.1]; omega)
    (fun k hk ρ hρ => by
      obtain ⟨hf, r20, r18, r19, r17⟩ := hρ
      obtain ⟨ρ2, h2⟩ : ∃ τ, τ = run [.add 21 11 18, .load 22 21] ρ := ⟨_, rfl⟩
      have f2 : ∀ i, i ≠ 21 → i ≠ 22 → ρ2 i = ρ i := by
        intro i a b; subst h2
        simp (disch := omega) only [run, List.foldl, BOp.eval, Function.update_of_ne]
      have v22 : ρ2 22 = (Xv I k : ℤ) := by
        have a11 : ρ 11 = XA I := by rw [hf 11 (by omega), h11]
        subst h2
        simp (disch := omega) only [run, List.foldl, BOp.eval, Function.update_of_ne,
          Function.update_self, a11, r18]
        rw [show ((XA I : ℤ) + k).toNat = XA I + k by omega, hf _ (by omega), hX k hk]
      obtain ⟨ρ3, cp, ep, p23, f3, hcp⟩ := pow_exec 23 24 22 3 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) ρ2 I.nU
        (by rw [f2 20 (by omega) (by omega), r20]) (by rw [f2 3 (by omega) (by omega), hf 3 (by omega), h3])
      have g : ∀ i, i ≠ 21 → i ≠ 22 → i ≠ 23 → i ≠ 24 → ρ3 i = ρ i := by
        intro i a b c d; rw [f3 i c d, f2 i a b]
      refine ⟨run [.mul 17 17 23, .add 18 18 20] ρ3, 2 + (cp + 2), ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · subst h2
        exact run_ops [.add 21 11 18, .load 22 21] [powLoop 23 24 22 3, O (.mul 17 17 23),
          O (.add 18 18 20)] (Exec.seq ep (exec_ops [.mul 17 17 23, .add 18 18 20] ρ3))
      · intro i hi
        simp (disch := omega) only [run, List.foldl, BOp.eval, Function.update_of_ne]
        rw [g i (by omega) (by omega) (by omega) (by omega), hf i hi]
      · simp (disch := omega) only [run, List.foldl, BOp.eval, Function.update_of_ne]
        rw [g 20 (by omega) (by omega) (by omega) (by omega), r20]
      · simp (disch := omega) only [run, List.foldl, BOp.eval, Function.update_of_ne,
          Function.update_self]
        rw [g 20 (by omega) (by omega) (by omega) (by omega), r20,
          g 18 (by omega) (by omega) (by omega) (by omega), r18]
        push_cast; ring
      · simp (disch := omega) only [run, List.foldl, BOp.eval, Function.update_of_ne]
        rw [g 19 (by omega) (by omega) (by omega) (by omega), r19]
      · simp (disch := omega) only [run, List.foldl, BOp.eval, Function.update_of_ne,
          Function.update_self]
        rw [g 17 (by omega) (by omega) (by omega) (by omega), r17, p23, v22,
          Finset.prod_range_succ]
        push_cast; ring
      · omega)
    σa h0
  obtain ⟨hfT, t20, _, _, t17⟩ := hI
  obtain ⟨ρs, hs⟩ : ∃ τ, τ = run [.mul 25 15 16, .div 25 25 17, .mod 25 25 14] ρT := ⟨_, rfl⟩
  have s20 : ρs 20 = 1 := by
    subst hs
    simp (disch := omega) only [run, List.foldl, BOp.eval, Function.update_of_ne]
    exact t20
  have s25 : ρs 25 = ((Pv I * Rv I / BEv I % Bv I : ℕ) : ℤ) := by
    subst hs
    simp (disch := omega) only [run, List.foldl, BOp.eval, Function.update_of_ne,
      Function.update_self]
    rw [hfT 15 (by omega), hfT 16 (by omega), hfT 14 (by omega), t17, h15, h16, h14]
    unfold BEv
    push_cast
    rfl
  by_cases hv : Pv I * Rv I / BEv I % Bv I = 0
  · have hc : ¬ ρs 20 ≤ ρs 25 := by rw [s20, s25, hv]; norm_num
    refine ⟨(BOp.const 0 1).eval ((BOp.const 1 0).eval ρs), 4 + (cL + (3 + ((1 + 2) + (1 + 0)))),
      ?_, ⟨?_, ?_⟩, ?_⟩
    · subst ha hs
      exact run_ops [.const 20 1, .const 17 1, .const 18 0, .sub 19 13 20]
        [.loop 18 19 bodyE, O (.mul 25 15 16), O (.div 25 25 17), O (.mod 25 25 14),
          .ite 20 25 (O (.const 1 1)) (O (.const 1 0)), O (.const 0 1)]
        (Exec.seq eL (run_ops [.mul 25 15 16, .div 25 25 17, .mod 25 25 14]
          [.ite 20 25 (O (.const 1 1)) (O (.const 1 0)), O (.const 0 1)]
          (Exec.seq (Exec.iteF hc (Exec.op _ _)) (Exec.seq (Exec.op _ _) (Exec.skip _)))))
    · simp [BOp.eval]
    · simp [BOp.eval, hv]
    · unfold cost5
      have : cL ≤ Tn I * (4 * I.nU + 8 + 2) + 2 := hcL
      nlinarith
  · have hc : ρs 20 ≤ ρs 25 := by rw [s20, s25]; omega
    refine ⟨(BOp.const 0 1).eval ((BOp.const 1 1).eval ρs), 4 + (cL + (3 + ((1 + 1) + (1 + 0)))),
      ?_, ⟨?_, ?_⟩, ?_⟩
    · subst ha hs
      exact run_ops [.const 20 1, .const 17 1, .const 18 0, .sub 19 13 20]
        [.loop 18 19 bodyE, O (.mul 25 15 16), O (.div 25 25 17), O (.mod 25 25 14),
          .ite 20 25 (O (.const 1 1)) (O (.const 1 0)), O (.const 0 1)]
        (Exec.seq eL (run_ops [.mul 25 15 16, .div 25 25 17, .mod 25 25 14]
          [.ite 20 25 (O (.const 1 1)) (O (.const 1 0)), O (.const 0 1)]
          (Exec.seq (Exec.iteT hc (Exec.op _ _)) (Exec.seq (Exec.op _ _) (Exec.skip _)))))
    · simp [BOp.eval]
    · simp [BOp.eval, hv]
    · unfold cost5
      have : cL ≤ Tn I * (4 * I.nU + 8 + 2) + 2 := hcL
      nlinarith
end FourBlockIP.FPT.T13.PC
namespace FourBlockIP.FPT.T13
open FourBlockIP.FPT.Supplement
variable (I : FairMatchingInstance)
theorem pphase_spec' : Triple pphase (St3 I) (St4 I) (cost3 I) := PC.pphase_main I
theorem ephase_spec' : Triple ephase (St5 I) (Final I) (cost5 I) := PC.ephase_main I
end FourBlockIP.FPT.T13
end
section
namespace FourBlockIP.FPT.T13
namespace RD
open FourBlockIP.FPT FourBlockIP.FPT.Supplement Finset
def odst : BOp → ℕ
  | .const d _ => d
  | .copy d _ => d
  | .add d _ _ => d
  | .sub d _ _ => d
  | .mul d _ _ => d
  | .div d _ _ => d
  | .mod d _ _ => d
  | .load d _ => d
  | .store _ _ => 0
def ost : BOp → Bool
  | .store _ _ => false
  | _ => true
def wr : Stmt → List ℕ
  | .skip => []
  | .op o => [odst o]
  | .seq s t => wr s ++ wr t
  | .ite _ _ s t => wr s ++ wr t
  | .loop _ _ s => wr s
def ns : Stmt → Bool
  | .skip => true
  | .op o => ost o
  | .seq s t => ns s && ns t
  | .ite _ _ s t => ns s && ns t
  | .loop _ _ s => ns s
theorem op_frame (o : BOp) (σ : Store) (hn : ost o = true) (i : ℕ) (hi : i ≠ odst o) :
    o.eval σ i = σ i := by
  cases o <;> simp_all [ost, odst, BOp.eval, Function.update_apply]
theorem frame {s : Stmt} {σ σ' : Store} {c : ℕ} (e : Exec s σ σ' c) :
    ns s = true → ∀ i, i ∉ wr s → σ' i = σ i := by
  induction e with
  | skip => intros; rfl
  | op o σ =>
    intro hn i hi
    exact op_frame o σ hn i (by simpa [wr] using hi)
  | @seq s t σ σ₁ σ₂ c₁ c₂ _ _ ih1 ih2 =>
    intro hn i hi
    simp only [ns, Bool.and_eq_true] at hn
    simp only [wr, List.mem_append, not_or] at hi
    rw [ih2 hn.2 i hi.2, ih1 hn.1 i hi.1]
  | @iteT a b s t σ σ' c _ _ ih =>
    intro hn i hi
    simp only [ns, Bool.and_eq_true] at hn
    simp only [wr, List.mem_append, not_or] at hi
    exact ih hn.1 i hi.1
  | @iteF a b s t σ σ' c _ _ ih =>
    intro hn i hi
    simp only [ns, Bool.and_eq_true] at hn
    simp only [wr, List.mem_append, not_or] at hi
    exact ih hn.2 i hi.2
  | loopF _ => intros; rfl
  | @loopT a b s σ σ₁ σ₂ c₁ c₂ _ _ _ ih1 ih2 =>
    intro hn i hi
    rw [ih2 hn i hi, ih1 hn i hi]
theorem frameL {s : Stmt} {σ σ' : Store} {c : ℕ} (e : Exec s σ σ' c) (hn : ns s = true)
    (L : List ℕ) (hL : (wr s).all (fun x => decide (x ∈ L)) = true) :
    ∀ i, i ∉ L → σ' i = σ i := by
  intro i hi
  apply frame e hn i
  intro hm
  have := List.all_eq_true.1 hL i hm
  simp at this
  exact hi this
theorem ex_op {o : BOp} {l : List Stmt} {σ σ' : Store} {c : ℕ}
    (h : Exec (seqL l) (o.eval σ) σ' c) : Exec (seqL (O o :: l)) σ σ' (1 + c) :=
  .seq (.op o σ) h
theorem ex_cons {s : Stmt} {l : List Stmt} {σ σ₁ σ' : Store} {c₁ c : ℕ}
    (h1 : Exec s σ σ₁ c₁) (h : Exec (seqL l) σ₁ σ' c) : Exec (seqL (s :: l)) σ σ' (c₁ + c) :=
  .seq h1 h
theorem ex_nil (σ : Store) : Exec (seqL []) σ σ 0 := .skip σ
theorem pw (p j a e : ℕ) (hpj : p ≠ j) (hpa : a ≠ p) (hja : a ≠ j) (hpe : e ≠ p) (hje : e ≠ j)
    (hp20 : p ≠ 20) (hj20 : j ≠ 20) (σ : Store) (h20 : σ 20 = 1) (he : 0 ≤ σ e) :
    ∃ σ' c, Exec (powLoop p j a e) σ σ' c ∧ σ' p = σ a ^ (σ e).toNat ∧
      (∀ i, i ≠ p → i ≠ j → σ' i = σ i) ∧ c ≤ 4 * (σ e).toNat + 4 := by
  have hl := Triple.loop (a := j) (b := e) (s := seqL [O (.mul p p a), O (.add j j 20)])
    (fun k τ => τ p = σ a ^ k ∧ τ j = (k : ℤ) + 1 ∧ ∀ i, i ≠ p → i ≠ j → τ i = σ i)
    (σ e).toNat 2 ?_ ?_ ((BOp.const j 1).eval ((BOp.const p 1).eval σ)) ?_
  · obtain ⟨σ', c, ex, ⟨h1, _, h3⟩, hc⟩ := hl
    refine ⟨σ', _, ex_op (ex_op (ex_cons ex (ex_nil _))), h1, h3, by omega⟩
  · intro k τ ⟨_, h2, h3⟩
    rw [h2, h3 e hpe hje]
    omega
  · intro k _ τ ⟨h1, h2, h3⟩
    refine ⟨_, _, ex_op (ex_op (ex_nil _)), ?_, by norm_num⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [BOp.eval, Function.update_apply, if_neg hpj, eq_self_iff_true, if_true, ↓reduceIte]
      rw [h1, h3 a hpa hja, pow_succ]
    · simp only [BOp.eval, Function.update_apply, eq_self_iff_true, if_true, ↓reduceIte, if_neg hj20, if_neg hpj.symm, if_neg (Ne.symm hp20)]
      rw [h2, h3 20 (Ne.symm hp20) (Ne.symm hj20), h20]; push_cast; ring
    · intro i hip hij
      simp only [BOp.eval, Function.update_apply, if_neg hij, if_neg hip]
      exact h3 i hip hij
  · refine ⟨?_, ?_, ?_⟩
    · simp [BOp.eval, Function.update_apply, hpj]
    · simp [BOp.eval, Function.update_apply]
    · intro i hip hij
      simp [BOp.eval, Function.update_apply, hip, hij]
end RD
end FourBlockIP.FPT.T13
end
section
namespace FourBlockIP.FPT.T13
namespace RD
open FourBlockIP.FPT FourBlockIP.FPT.Supplement Finset
def xbody : Stmt := seqL [O (.sub 29 3 25), powLoop 27 28 36 29, O (.add 24 24 27), O (.add 25 25 20)]
def xloop : Stmt := .loop 25 26 xbody
theorem xl (σ : Store) (n m hi a : ℕ) (h3 : σ 3 = n) (h20 : σ 20 = 1) (h36 : σ 36 = a)
    (h25 : σ 25 = m) (h26 : σ 26 = hi) (h24 : σ 24 = 0) (hmh : m ≤ hi) (hhn : hi ≤ n) :
    ∃ σ' c, Exec xloop σ σ' c ∧ σ' 24 = ((∑ i ∈ range (hi + 1 - m), a ^ (n - (m + i)) : ℕ) : ℤ) ∧
      c ≤ (n + 1) * (4 * n + 9) + 2 := by
  have hl := Triple.loop (a := 25) (b := 26) (s := xbody)
    (fun k τ => τ 25 = ((m + k : ℕ) : ℤ) ∧ τ 24 = ((∑ i ∈ range k, a ^ (n - (m + i)) : ℕ) : ℤ) ∧
      τ 3 = n ∧ τ 20 = 1 ∧ τ 26 = hi ∧ τ 36 = a) (hi + 1 - m) (4 * n + 7) ?_ ?_ σ ?_
  · obtain ⟨σ', c, ex, ⟨_, h2, _⟩, hc⟩ := hl
    refine ⟨σ', c, ex, h2, ?_⟩
    have : (hi + 1 - m) * (4 * n + 7 + 2) ≤ (n + 1) * (4 * n + 9) :=
      Nat.mul_le_mul (by omega) le_rfl
    omega
  · intro k τ ⟨h1, _, _, _, h5, _⟩
    rw [h1, h5]; push_cast; omega
  · intro k hk τ ⟨h1, h2, h3', h20', h26', h36'⟩
    have hmk : m + k ≤ n := by omega
    set τ1 := (BOp.sub 29 3 25).eval τ with hτ1
    have e29 : τ1 29 = ((n - (m + k) : ℕ) : ℤ) := by
      simp only [hτ1, BOp.eval, Function.update_apply, ↓reduceIte]
      rw [h3', h1, Nat.cast_sub hmk]
    have t1 : ∀ i, i ≠ 29 → τ1 i = τ i := fun i hi => by
      simp only [hτ1, BOp.eval, Function.update_apply, if_neg hi]
    obtain ⟨τ2, c2, e2, p2, f2, hc2⟩ := pw 27 28 36 29 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) τ1
      (by rw [t1 20 (by norm_num), h20']) (by rw [e29]; positivity)
    have t2 : ∀ i, i ≠ 27 → i ≠ 28 → i ≠ 29 → τ2 i = τ i := fun i a b c => by
      rw [f2 i a b, t1 i c]
    have v27 : τ2 27 = ((a ^ (n - (m + k)) : ℕ) : ℤ) := by
      rw [p2, e29, t1 36 (by norm_num), h36']; simp
    refine ⟨_, _, ex_op (ex_cons e2 (ex_op (ex_op (ex_nil _)))), ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [BOp.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      · rw [t2 25 (by norm_num) (by norm_num) (by norm_num), t2 20 (by norm_num) (by norm_num)
          (by norm_num), h1, h20']; push_cast; ring
      · rw [t2 24 (by norm_num) (by norm_num) (by norm_num), v27, h2, sum_range_succ]; push_cast; ring
      · rw [t2 3 (by norm_num) (by norm_num) (by norm_num), h3']
      · rw [t2 20 (by norm_num) (by norm_num) (by norm_num), h20']
      · rw [t2 26 (by norm_num) (by norm_num) (by norm_num), h26']
      · rw [t2 36 (by norm_num) (by norm_num) (by norm_num), h36']
    · rw [e29] at hc2; simp only [Int.toNat_natCast] at hc2
      have : n - (m + k) ≤ n := Nat.sub_le _ _
      omega
  · exact ⟨by rw [h25]; simp, by rw [h24]; simp, h3, h20, h26, h36⟩
theorem itemin (τ : Store) : ∃ τ' c, Exec (.ite 26 3 .skip (O (.copy 26 3))) τ τ' c ∧
    τ' 26 = min (τ 26) (τ 3) ∧ (∀ i, i ≠ 26 → τ' i = τ i) ∧ c ≤ 3 := by
  by_cases h : τ 26 ≤ τ 3
  · exact ⟨τ, _, .iteT h (.skip τ), by simp [h], fun _ _ => rfl, by norm_num⟩
  · refine ⟨_, _, .iteF h (.op _ τ), ?_, ?_, by norm_num⟩
    · simp only [BOp.eval, Function.update_apply, ↓reduceIte]; omega
    · intro i hi; simp only [BOp.eval, Function.update_apply, if_neg hi]
end RD
end FourBlockIP.FPT.T13
end
section
namespace FourBlockIP.FPT.T13
namespace RD
open FourBlockIP.FPT FourBlockIP.FPT.Supplement Finset
variable (I : FairMatchingInstance)
def cbody : Stmt := seqL [O (.const 24 0), O (.copy 25 21), O (.add 26 21 6),
        .ite 26 3 .skip (O (.copy 26 3)),
        O (.mul 35 18 5), O (.add 35 35 23), O (.add 35 35 11), O (.load 36 35),
        xloop, O (.mul 22 22 24), O (.add 23 23 20)]
def cloop : Stmt := .loop 23 34 cbody
def Wd (v c m : ℕ) : ℕ :=
  ∑ i ∈ range (min (m + I.ell) I.nU + 1 - m), Xv I (v * I.nC + c) ^ (I.nU - (m + i))
theorem XA_ge : 768 ≤ XA I := by have := Base_ge I; unfold XA; omega
theorem addr_lt (v c : ℕ) (hv : v < I.k) (hc : c < I.nC) : v * I.nC + c < Tn I := by
  unfold Tn
  have : (v + 1) * I.nC ≤ I.k * I.nC := Nat.mul_le_mul_right _ hv
  nlinarith
theorem addr_lt' (v : ℕ) (hv : v < I.k) : I.k * I.nC + v < Tn I := by
  unfold Tn; rw [Nat.mul_succ]; omega
theorem cl (σ : Store) (v m : ℕ) (hv : v < I.k) (hm : m ≤ I.nU) (h3 : σ 3 = I.nU)
    (h5 : σ 5 = I.nC) (h6 : σ 6 = I.ell) (h11 : σ 11 = XA I) (h20 : σ 20 = 1)
    (hX : ∀ idx < Tn I, σ (XA I + idx) = Xv I idx) (h18 : σ 18 = v) (h21 : σ 21 = m)
    (h22 : σ 22 = 1) (h23 : σ 23 = 0) (h34 : σ 34 = (I.nC : ℤ) - 1) :
    ∃ σ' c, Exec cloop σ σ' c ∧ σ' 22 = ((∏ c ∈ range I.nC, Wd I v c m : ℕ) : ℤ) ∧
      c ≤ I.nC * (38 + (I.nU + 1) * (4 * I.nU + 20) + 2) + 2 := by
  have hXA := XA_ge I
  have hl := Triple.loop (a := 23) (b := 34) (s := cbody)
    (fun k τ => (∀ i, i ∉ [22, 23, 24, 25, 26, 27, 28, 29, 35, 36] → τ i = σ i) ∧
      τ 23 = (k : ℤ) ∧ τ 22 = ((∏ c ∈ range k, Wd I v c m : ℕ) : ℤ))
    I.nC (38 + (I.nU + 1) * (4 * I.nU + 20)) ?_ ?_ σ ?_
  · obtain ⟨σ', c, ex, ⟨_, _, h2⟩, hc⟩ := hl
    exact ⟨σ', c, ex, h2, hc⟩
  · intro k τ ⟨hf, h1, _⟩
    rw [h1, hf 34 (by simp), h34]; omega
  · intro k hk τ ⟨hf, h1, h2⟩
    have g : ∀ i, i ∉ [22, 23, 24, 25, 26, 27, 28, 29, 35, 36] → τ i = σ i := hf
    set τa := (BOp.add 26 21 6).eval ((BOp.copy 25 21).eval ((BOp.const 24 0).eval τ)) with hτa
    obtain ⟨τb, cb, eb, vb, fb, hcb⟩ := itemin τa
    set τc := (BOp.load 36 35).eval ((BOp.add 35 35 11).eval ((BOp.add 35 35 23).eval
      ((BOp.mul 35 18 5).eval τb))) with hτc
    have ta : ∀ i, i ≠ 24 → i ≠ 25 → i ≠ 26 → τa i = τ i := fun i a b c => by
      simp only [hτa, BOp.eval, Function.update_apply, if_neg a, if_neg b, if_neg c]
    have tb : ∀ i, i ≠ 24 → i ≠ 25 → i ≠ 26 → τb i = τ i := fun i a b c => by
      rw [fb i c, ta i a b c]
    have a35 : τb 18 * τb 5 + τb 23 + τb 11 = ((XA I + (v * I.nC + k) : ℕ) : ℤ) := by
      rw [tb 18 (by norm_num) (by norm_num) (by norm_num), tb 5 (by norm_num) (by norm_num)
        (by norm_num), tb 23 (by norm_num) (by norm_num) (by norm_num), tb 11 (by norm_num)
        (by norm_num) (by norm_num), g 18 (by simp), g 5 (by simp), g 11 (by simp), h1, h18, h5,
        h11]
      push_cast; ring
    have hidx := addr_lt I v k hv hk
    have tc36 : τc 36 = Xv I (v * I.nC + k) := by
      simp only [hτc, BOp.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      rw [a35, Int.toNat_natCast]
      have n35 : XA I + (v * I.nC + k) ≠ 35 := by omega
      simp only [if_neg n35]
      rw [tb _ (by omega) (by omega) (by omega), g _ (by simp; omega), hX _ hidx]
    have tc : ∀ i, i ≠ 35 → i ≠ 36 → τc i = τb i := fun i a b => by
      simp only [hτc, BOp.eval, Function.update_apply, Nat.reduceEqDiff, if_neg a, if_neg b]
    have tc26 : τc 26 = ((min (m + I.ell) I.nU : ℕ) : ℤ) := by
      rw [tc 26 (by norm_num) (by norm_num), vb]
      simp only [hτa, BOp.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      rw [g 21 (by simp), g 6 (by simp), g 3 (by simp), h21, h6, h3]; push_cast; rfl
    have tc25 : τc 25 = (m : ℤ) := by
      rw [tc 25 (by norm_num) (by norm_num), fb 25 (by norm_num)]
      simp only [hτa, BOp.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      rw [g 21 (by simp), h21]
    have tc24 : τc 24 = 0 := by
      rw [tc 24 (by norm_num) (by norm_num), fb 24 (by norm_num)]
      simp only [hτa, BOp.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
    have tc3 : τc 3 = I.nU := by
      rw [tc 3 (by norm_num) (by norm_num), tb 3 (by norm_num) (by norm_num) (by norm_num),
        g 3 (by simp), h3]
    have tc20 : τc 20 = 1 := by
      rw [tc 20 (by norm_num) (by norm_num), tb 20 (by norm_num) (by norm_num) (by norm_num),
        g 20 (by simp), h20]
    obtain ⟨τd, cd, ed, vd, hcd⟩ := xl τc I.nU m (min (m + I.ell) I.nU) (Xv I (v * I.nC + k))
      tc3 tc20 tc36 tc25 tc26 tc24 (by omega) (by omega)
    have fd := frameL ed (by decide) [24, 25, 27, 28, 29] (by decide)
    refine ⟨_, _, ex_op (ex_op (ex_op (ex_cons eb (ex_op (ex_op (ex_op (ex_op (ex_cons ed
      (ex_op (ex_op (ex_nil _))))))))))), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
      obtain ⟨n22, n23, n24, n25, n26, n27, n28, n29, n35, n36⟩ := hi
      simp only [BOp.eval, Function.update_apply, if_neg n22, if_neg n23]
      rw [fd i (by simp; omega), tc i n35 n36, tb i n24 n25 n26, g i (by simp; omega)]
    · simp only [BOp.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      rw [fd 23 (by simp), tc 23 (by norm_num) (by norm_num),
        tb 23 (by norm_num) (by norm_num) (by norm_num), h1, fd 20 (by simp), tc20]
      push_cast; ring
    · simp only [BOp.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      rw [fd 22 (by simp), tc 22 (by norm_num) (by norm_num),
        tb 22 (by norm_num) (by norm_num) (by norm_num), h2, vd, prod_range_succ]
      unfold Wd; push_cast; ring
    · have : (I.nU + 1) * (4 * I.nU + 9) ≤ (I.nU + 1) * (4 * I.nU + 20) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
  · exact ⟨fun i _ => rfl, h23, by rw [h22]; simp⟩
end RD
end FourBlockIP.FPT.T13
end
section
namespace FourBlockIP.FPT.T13
namespace RD
open FourBlockIP.FPT FourBlockIP.FPT.Supplement Finset
variable (I : FairMatchingInstance)
def mbody : Stmt := seqL [O (.const 22 1), O (.const 23 0), O (.sub 34 5 20), cloop,
  O (.add 19 19 22), O (.add 21 21 20)]
def mloop : Stmt := .loop 21 3 mbody
def Md (v : ℕ) : ℕ := ∑ m ∈ range (I.nU + 1), ∏ c ∈ range I.nC, Wd I v c m
theorem ml (σ : Store) (v : ℕ) (hv : v < I.k) (h3 : σ 3 = I.nU)
    (h5 : σ 5 = I.nC) (h6 : σ 6 = I.ell) (h11 : σ 11 = XA I) (h20 : σ 20 = 1)
    (hX : ∀ idx < Tn I, σ (XA I + idx) = Xv I idx) (h18 : σ 18 = v) (h19 : σ 19 = 0)
    (h21 : σ 21 = 0) :
    ∃ σ' c, Exec mloop σ σ' c ∧ σ' 19 = (Md I v : ℤ) ∧
      c ≤ (I.nU + 1) * (20 + I.nC * (40 + (I.nU + 1) * (4 * I.nU + 20))) + 2 := by
  have hXA := XA_ge I
  have hl := Triple.loop (a := 21) (b := 3) (s := mbody)
    (fun k τ => (∀ i, i ∉ [19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 34, 35, 36] → τ i = σ i) ∧
      τ 21 = (k : ℤ) ∧ τ 19 = ((∑ m ∈ range k, ∏ c ∈ range I.nC, Wd I v c m : ℕ) : ℤ))
    (I.nU + 1) (18 + I.nC * (40 + (I.nU + 1) * (4 * I.nU + 20))) ?_ ?_ σ ?_
  · obtain ⟨σ', c, ex, ⟨_, _, h2⟩, hc⟩ := hl
    refine ⟨σ', c, ex, h2, ?_⟩
    have : (I.nU + 1) * (18 + I.nC * (40 + (I.nU + 1) * (4 * I.nU + 20)) + 2) =
      (I.nU + 1) * (20 + I.nC * (40 + (I.nU + 1) * (4 * I.nU + 20))) := by ring
    rw [this] at hc; exact hc
  · intro k τ ⟨hf, h1, _⟩
    rw [h1, hf 3 (by simp), h3]; omega
  · intro k hk τ ⟨g, h1, h2⟩
    set τa := (BOp.sub 34 5 20).eval ((BOp.const 23 0).eval ((BOp.const 22 1).eval τ)) with hτa
    have ta' : ∀ i, i ≠ 22 → i ≠ 23 → i ≠ 34 → τa i = τ i := fun i a b c => by
      simp only [hτa, BOp.eval, Function.update_apply, if_neg a, if_neg b, if_neg c]
    have ta : ∀ i, i ≠ 22 → i ≠ 23 → i ≠ 34 → i ≠ 19 → i ≠ 21 → i ≠ 24 → i ≠ 25 → i ≠ 26 →
        i ≠ 27 → i ≠ 28 → i ≠ 29 → i ≠ 35 → i ≠ 36 → τa i = σ i := fun i a b c d e f g' h k l m n o => by
      rw [ta' i a b c]; exact g i (by simp; omega)
    obtain ⟨τb, cb, eb, vb, hcb⟩ := cl I τa v k hv (by omega)
      (by rw [ta 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h3])
      (by rw [ta 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h5])
      (by rw [ta 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h6])
      (by rw [ta 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h11])
      (by rw [ta 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h20])
      (fun idx hidx => by rw [ta _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hX idx hidx])
      (by rw [ta 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h18])
      (by rw [ta' 21 (by norm_num) (by norm_num) (by norm_num), h1])
      (by simp only [hτa, BOp.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte])
      (by simp only [hτa, BOp.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte])
      (by
        simp only [hτa, BOp.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
        rw [g 5 (by simp), g 20 (by simp), h5, h20])
    have fb := frameL eb (by decide) [22, 23, 24, 25, 26, 27, 28, 29, 35, 36] (by decide)
    refine ⟨_, _, ex_op (ex_op (ex_op (ex_cons eb (ex_op (ex_op (ex_nil _)))))), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
      obtain ⟨n19, n21, n22, n23, n24, n25, n26, n27, n28, n29, n34, n35, n36⟩ := hi
      simp only [BOp.eval, Function.update_apply, if_neg n19, if_neg n21]
      rw [fb i (by simp; omega), ta' i n22 n23 n34]; exact g i (by simp; omega)
    · simp only [BOp.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      rw [fb 21 (by simp), fb 20 (by simp), ta 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        h20]
      simp only [hτa, BOp.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      rw [h1]; push_cast; ring
    · simp only [BOp.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      rw [fb 19 (by simp), vb]
      simp only [hτa, BOp.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      rw [h2, sum_range_succ]; push_cast; ring
    · have : I.nC * (38 + (I.nU + 1) * (4 * I.nU + 20) + 2) =
        I.nC * (40 + (I.nU + 1) * (4 * I.nU + 20)) := by ring
      omega
  · exact ⟨fun i _ => rfl, h21, by rw [h19]; simp⟩
def ybody : Stmt := seqL [
  .ite 7 31 (.ite 31 8 (seqL [O (.sub 29 3 31), powLoop 27 28 36 29, O (.add 30 30 27)]) .skip) .skip,
  O (.add 31 31 20)]
def yloop : Stmt := .loop 31 3 ybody
theorem yl (σ : Store) (a : ℕ) (h3 : σ 3 = I.nU) (h7 : σ 7 = I.qMinus) (h8 : σ 8 = I.qPlus)
    (h20 : σ 20 = 1) (h36 : σ 36 = a) (h30 : σ 30 = 0) (h31 : σ 31 = 0) :
    ∃ σ' c, Exec yloop σ σ' c ∧
      σ' 30 = ((∑ y ∈ (range (I.nU + 1)).filter
        (fun y : ℕ => I.qMinus ≤ (y : ℤ) ∧ (y : ℤ) ≤ I.qPlus), a ^ (I.nU - y) : ℕ) : ℤ) ∧
      c ≤ (I.nU + 1) * (4 * I.nU + 40) + 2 := by
  have hl := Triple.loop (a := 31) (b := 3) (s := ybody)
    (fun k τ => (∀ i, i ∉ [27, 28, 29, 30, 31] → τ i = σ i) ∧ τ 31 = (k : ℤ) ∧
      τ 30 = ((∑ y ∈ (range k).filter
        (fun y : ℕ => I.qMinus ≤ (y : ℤ) ∧ (y : ℤ) ≤ I.qPlus), a ^ (I.nU - y) : ℕ) : ℤ))
    (I.nU + 1) (4 * I.nU + 38) ?_ ?_ σ ?_
  · obtain ⟨σ', c, ex, ⟨_, _, h2⟩, hc⟩ := hl
    exact ⟨σ', c, ex, h2, hc⟩
  · intro k τ ⟨hf, h1, _⟩
    rw [h1, hf 3 (by simp), h3]; omega
  · intro k hk τ ⟨g, h1, h2⟩
    have t7 : τ 7 = I.qMinus := by rw [g 7 (by simp), h7]
    have t8 : τ 8 = I.qPlus := by rw [g 8 (by simp), h8]
    have hsum : ∀ (b : Prop) [Decidable b], (I.qMinus ≤ (k : ℤ) ∧ (k : ℤ) ≤ I.qPlus ↔ b) →
        ((∑ y ∈ (range (k + 1)).filter
          (fun y : ℕ => I.qMinus ≤ (y : ℤ) ∧ (y : ℤ) ≤ I.qPlus), a ^ (I.nU - y) : ℕ) : ℤ) =
        τ 30 + if b then ((a ^ (I.nU - k) : ℕ) : ℤ) else 0 := by
      intro b _ hb
      rw [h2, sum_filter, sum_filter, sum_range_succ]
      by_cases hh : b
      · rw [if_pos (hb.2 hh), if_pos hh]; push_cast; ring
      · rw [if_neg (fun h => hh (hb.1 h)), if_neg hh]; push_cast; ring
    by_cases q1 : τ 7 ≤ τ 31
    · by_cases q2 : τ 31 ≤ τ 8
      · set τ1 := (BOp.sub 29 3 31).eval τ with hτ1
        have hkn : k ≤ I.nU := by omega
        have e29 : τ1 29 = ((I.nU - k : ℕ) : ℤ) := by
          simp only [hτ1, BOp.eval, Function.update_apply, ↓reduceIte]
          rw [g 3 (by simp), h3, h1, Nat.cast_sub hkn]
        have t1 : ∀ i, i ≠ 29 → τ1 i = τ i := fun i hi => by
          simp only [hτ1, BOp.eval, Function.update_apply, if_neg hi]
        obtain ⟨τ2, c2, e2, p2, f2, hc2⟩ := pw 27 28 36 29 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) τ1
          (by rw [t1 20 (by norm_num), g 20 (by simp), h20]) (by rw [e29]; positivity)
        have t2 : ∀ i, i ≠ 27 → i ≠ 28 → i ≠ 29 → τ2 i = τ i := fun i a b c => by
          rw [f2 i a b, t1 i c]
        have v27 : τ2 27 = ((a ^ (I.nU - k) : ℕ) : ℤ) := by
          rw [p2, e29, t1 36 (by norm_num), g 36 (by simp), h36]; simp
        refine ⟨_, _, ex_cons (.iteT q1 (.iteT q2 (ex_op (ex_cons e2 (ex_op (ex_nil _))))))
          (ex_op (ex_nil _)), ⟨?_, ?_, ?_⟩, ?_⟩
        · intro i hi
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
          obtain ⟨n27, n28, n29, n30, n31⟩ := hi
          simp only [BOp.eval, Function.update_apply, if_neg n30, if_neg n31]
          rw [t2 i n27 n28 n29, g i (by simp; omega)]
        · simp only [BOp.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
          rw [t2 31 (by norm_num) (by norm_num) (by norm_num), t2 20 (by norm_num) (by norm_num)
            (by norm_num), h1, g 20 (by simp), h20]; push_cast; ring
        · simp only [BOp.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
          rw [hsum True (by rw [← t7, ← t8, ← h1]; simp [q1, q2]), if_pos trivial, v27,
            t2 30 (by norm_num) (by norm_num) (by norm_num)]
        · rw [e29] at hc2; simp only [Int.toNat_natCast] at hc2
          have : I.nU - k ≤ I.nU := Nat.sub_le _ _
          omega
      · refine ⟨_, _, ex_cons (.iteT q1 (.iteF q2 (.skip τ))) (ex_op (ex_nil _)), ⟨?_, ?_, ?_⟩, ?_⟩
        · intro i hi
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
          simp only [BOp.eval, Function.update_apply, if_neg hi.2.2.2.2]
          exact g i (by simp; omega)
        · simp only [BOp.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
          rw [h1, g 20 (by simp), h20]; push_cast; ring
        · simp only [BOp.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
          rw [hsum False (by rw [← t7, ← t8, ← h1]; simp [q2]), if_neg not_false]; ring
        · omega
    · refine ⟨_, _, ex_cons (.iteF q1 (.skip τ)) (ex_op (ex_nil _)), ⟨?_, ?_, ?_⟩, ?_⟩
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
        simp only [BOp.eval, Function.update_apply, if_neg hi.2.2.2.2]
        exact g i (by simp; omega)
      · simp only [BOp.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
        rw [h1, g 20 (by simp), h20]; push_cast; ring
      · simp only [BOp.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
        rw [hsum False (by rw [← t7, ← t8, ← h1]; simp [q1]), if_neg not_false]; ring
      · omega
  · exact ⟨fun i _ => rfl, h31, by rw [h30]; simp⟩
end RD
end FourBlockIP.FPT.T13
end
section
namespace FourBlockIP.FPT.T13
namespace RD
open FourBlockIP.FPT FourBlockIP.FPT.Supplement Finset
variable (I : FairMatchingInstance)
def Yd (v : ℕ) : ℕ := ∑ y ∈ (range (I.nU + 1)).filter
  (fun y : ℕ => I.qMinus ≤ (y : ℤ) ∧ (y : ℤ) ≤ I.qPlus), Xv I (I.k * I.nC + v) ^ (I.nU - y)
def vbody : Stmt := seqL [O (.const 19 0), O (.const 21 0), mloop, O (.const 30 0),
  O (.const 31 0), O (.mul 37 4 5), O (.add 37 37 18), O (.add 37 37 11), O (.load 36 37), yloop,
  O (.mul 38 19 30), O (.mul 16 16 38), O (.add 18 18 20)]
def vloop : Stmt := .loop 18 33 vbody
theorem rphase_eq : rphase = seqL [O (.const 20 1), O (.const 16 1), O (.const 18 0),
    O (.sub 33 4 20), vloop] := rfl
def VC : ℕ := 60 + (I.nU + 1) * (20 + I.nC * (40 + (I.nU + 1) * (4 * I.nU + 20))) +
  (I.nU + 1) * (4 * I.nU + 40)
theorem vl (σ : Store) (h3 : σ 3 = I.nU) (h4 : σ 4 = I.k)
    (h5 : σ 5 = I.nC) (h6 : σ 6 = I.ell) (h7 : σ 7 = I.qMinus) (h8 : σ 8 = I.qPlus)
    (h11 : σ 11 = XA I) (h20 : σ 20 = 1)
    (hX : ∀ idx < Tn I, σ (XA I + idx) = Xv I idx) (h16 : σ 16 = 1) (h18 : σ 18 = 0)
    (h33 : σ 33 = (I.k : ℤ) - 1) :
    ∃ σ' c, Exec vloop σ σ' c ∧
      (∀ i, i ∉ [16, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38] →
        σ' i = σ i) ∧
      σ' 16 = ((∏ v ∈ range I.k, Md I v * Yd I v : ℕ) : ℤ) ∧ c ≤ I.k * VC I + 2 := by
  have hXA := XA_ge I
  have hl := Triple.loop (a := 18) (b := 33) (s := vbody)
    (fun k τ => (∀ i, i ∉ [16, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37,
        38] → τ i = σ i) ∧
      τ 18 = (k : ℤ) ∧ τ 16 = ((∏ v ∈ range k, Md I v * Yd I v : ℕ) : ℤ))
    I.k (VC I - 2) ?_ ?_ σ ?_
  · obtain ⟨σ', c, ex, ⟨h1, _, h2⟩, hc⟩ := hl
    refine ⟨σ', c, ex, h1, h2, ?_⟩
    have : VC I - 2 + 2 = VC I := by unfold VC; omega
    rw [this] at hc; exact hc
  · intro k τ ⟨hf, h1, _⟩
    rw [h1, hf 33 (by simp), h33]; omega
  · intro k hk τ ⟨g, h1, h2⟩
    set τa := (BOp.const 21 0).eval ((BOp.const 19 0).eval τ) with hτa
    have ta' : ∀ i, i ≠ 19 → i ≠ 21 → τa i = τ i := fun i a b => by
      simp only [hτa, BOp.eval, Function.update_apply, if_neg a, if_neg b]
    have gs : ∀ i, i < 16 ∨ i = 20 ∨ i = 33 ∨ 39 ≤ i → τ i = σ i := fun i hi =>
      g i (by simp; omega)
    obtain ⟨τb, cb, eb, vb, hcb⟩ := ml I τa k hk
      (by rw [ta' 3 (by norm_num) (by norm_num), gs 3 (by norm_num), h3])
      (by rw [ta' 5 (by norm_num) (by norm_num), gs 5 (by norm_num), h5])
      (by rw [ta' 6 (by norm_num) (by norm_num), gs 6 (by norm_num), h6])
      (by rw [ta' 11 (by norm_num) (by norm_num), gs 11 (by norm_num), h11])
      (by rw [ta' 20 (by norm_num) (by norm_num), gs 20 (by norm_num), h20])
      (fun idx hidx => by rw [ta' _ (by omega) (by omega), gs _ (by omega), hX idx hidx])
      (by rw [ta' 18 (by norm_num) (by norm_num), h1])
      (by simp only [hτa, BOp.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte])
      (by simp only [hτa, BOp.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte])
    have fb := frameL eb (by decide) [19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 34, 35, 36]
      (by decide)
    have tb : ∀ i, i ∉ [19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 34, 35, 36] → τb i = τ i :=
      fun i hi => by
        rw [fb i hi, ta' i (by intro h; apply hi; simp [h]) (by intro h; apply hi; simp [h])]
    set τc := (BOp.load 36 37).eval ((BOp.add 37 37 11).eval ((BOp.add 37 37 18).eval
      ((BOp.mul 37 4 5).eval ((BOp.const 31 0).eval ((BOp.const 30 0).eval τb))))) with hτc
    have a37 : τb 4 * τb 5 + τb 18 + τb 11 = ((XA I + (I.k * I.nC + k) : ℕ) : ℤ) := by
      rw [tb 4 (by simp), tb 5 (by simp), tb 18 (by simp), tb 11 (by simp), gs 4 (by norm_num),
        gs 5 (by norm_num), gs 11 (by norm_num), h4, h5, h11, h1]
      push_cast; ring
    have hidx := addr_lt' I k hk
    have tc : ∀ i, i ≠ 30 → i ≠ 31 → i ≠ 36 → i ≠ 37 → τc i = τb i := fun i a b c d => by
      simp only [hτc, BOp.eval, Function.update_apply, if_neg a, if_neg b, if_neg c, if_neg d]
    have tc36 : τc 36 = Xv I (I.k * I.nC + k) := by
      simp only [hτc, BOp.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      rw [a37, Int.toNat_natCast]
      have n37 : XA I + (I.k * I.nC + k) ≠ 37 := by omega
      have n31 : XA I + (I.k * I.nC + k) ≠ 31 := by omega
      have n30 : XA I + (I.k * I.nC + k) ≠ 30 := by omega
      simp only [if_neg n37, if_neg n31, if_neg n30]
      rw [tb _ (by simp; omega), gs _ (by omega), hX _ hidx]
    obtain ⟨τd, cd, ed, vd, hcd⟩ := yl I τc (Xv I (I.k * I.nC + k))
      (by rw [tc 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num), tb 3 (by simp),
        gs 3 (by norm_num), h3])
      (by rw [tc 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num), tb 7 (by simp),
        gs 7 (by norm_num), h7])
      (by rw [tc 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num), tb 8 (by simp),
        gs 8 (by norm_num), h8])
      (by rw [tc 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num), tb 20 (by simp),
        gs 20 (by norm_num), h20])
      tc36
      (by simp only [hτc, BOp.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte])
      (by simp only [hτc, BOp.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte])
    have fd := frameL ed (by decide) [27, 28, 29, 30, 31] (by decide)
    refine ⟨_, _, ex_op (ex_op (ex_cons eb (ex_op (ex_op (ex_op (ex_op (ex_op (ex_op (ex_cons ed (ex_op (ex_op (ex_op (ex_nil _))))))))))))), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i hi
      have hi' := hi
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi'
      obtain ⟨n16, n18, n19, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n34, n35,
        n36, n37, n38⟩ := hi'
      simp only [BOp.eval, Function.update_apply, if_neg n16, if_neg n18, if_neg n38]
      rw [fd i (by simp; omega), tc i n30 n31 n36 n37, tb i (by simp; omega), g i hi]
    · simp only [BOp.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      rw [fd 18 (by simp), tc 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        tb 18 (by simp), h1, fd 20 (by simp), tc 20 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num), tb 20 (by simp), gs 20 (by norm_num), h20]
      push_cast; ring
    · simp only [BOp.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      rw [fd 16 (by simp), tc 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        tb 16 (by simp), h2, fd 19 (by simp), tc 19 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num), vb, vd, prod_range_succ]
      unfold Yd; push_cast; ring
    · have hv : VC I = 60 + (I.nU + 1) * (20 + I.nC * (40 + (I.nU + 1) * (4 * I.nU + 20))) +
        (I.nU + 1) * (4 * I.nU + 40) := rfl
      omega
  · exact ⟨fun i _ => rfl, h18, by rw [h16]; simp⟩
theorem window (m : ℕ) (hm : m ≤ I.nU) (f : ℕ → ℕ) :
    ∑ x ∈ (range (I.nU + 1)).filter (fun x => m ≤ x ∧ x ≤ m + I.ell), f x =
      ∑ i ∈ range (min (m + I.ell) I.nU + 1 - m), f (m + i) := by
  have : (range (I.nU + 1)).filter (fun x => m ≤ x ∧ x ≤ m + I.ell) =
      Ico m (min (m + I.ell) I.nU + 1) := by
    ext x; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, sum_Ico_eq_sum_range]
theorem Rv_eq : Rv I = ∏ v ∈ range I.k, Md I v * Yd I v := by
  unfold Rv
  rw [← Fin.prod_univ_eq_prod_range (fun v => Md I v * Yd I v)]
  apply prod_congr rfl
  intro v _
  unfold Md Yd
  congr 1
  apply sum_congr rfl
  intro m hm
  rw [← Fin.prod_univ_eq_prod_range (fun c => Wd I v c m)]
  apply prod_congr rfl
  intro c _
  unfold Wd
  exact window I m (by simp at hm; omega) _
theorem St4_frame (σ σ' : Store) (h : St4 I σ) (hf : ∀ i, i < 16 ∨ 39 ≤ i → σ' i = σ i) :
    St4 I σ' := by
  have hXA := XA_ge I
  have hB := Base_ge I
  obtain ⟨⟨⟨hinp, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, h12, h13, h14, hX⟩, h15⟩ := h
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j hj; rw [hf _ (by omega)]; exact hinp j hj
  all_goals first
    | (intro idx hidx; rw [hf _ (by omega)]; exact hX idx hidx)
    | (rw [hf _ (by norm_num)]; assumption)
theorem rphase_spec' : Triple rphase (St4 I) (St5 I) (cost4 I) := by
  intro σ hσ
  have hσ' := hσ
  obtain ⟨⟨⟨_, _, _, h3, h4, h5, h6, h7, h8, _, _, h11⟩, _, _, _, hX⟩, _⟩ := hσ'
  set τ := (BOp.sub 33 4 20).eval ((BOp.const 18 0).eval ((BOp.const 16 1).eval
    ((BOp.const 20 1).eval σ))) with hτ
  have hXA := XA_ge I
  have t : ∀ i, i ≠ 16 → i ≠ 18 → i ≠ 20 → i ≠ 33 → τ i = σ i := fun i a b c d => by
    simp only [hτ, BOp.eval, Function.update_apply, if_neg a, if_neg b, if_neg c, if_neg d]
  obtain ⟨σ', c, ev, fv, v16, hc⟩ := vl I τ
    (by rw [t 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h3])
    (by rw [t 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h4])
    (by rw [t 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h5])
    (by rw [t 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h6])
    (by rw [t 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h7])
    (by rw [t 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h8])
    (by rw [t 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h11])
    (by simp only [hτ, BOp.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte])
    (fun idx hidx => by rw [t _ (by omega) (by omega) (by omega) (by omega), hX idx hidx])
    (by simp only [hτ, BOp.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte])
    (by simp only [hτ, BOp.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte])
    (by
      simp only [hτ, BOp.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      rw [h4])
  refine ⟨σ', 1 + (1 + (1 + (1 + (c + 0)))), ?_, ⟨St4_frame I σ σ' hσ (fun i hi => ?_), ?_⟩, ?_⟩
  · rw [rphase_eq]
    exact ex_op (ex_op (ex_op (ex_op (ex_cons ev (ex_nil _)))))
  · rw [fv i (by simp; omega), t i (by omega) (by omega) (by omega) (by omega)]
  · rw [v16, Rv_eq]
  · have hv : VC I = 60 + (I.nU + 1) * (20 + I.nC * (40 + (I.nU + 1) * (4 * I.nU + 20))) +
        (I.nU + 1) * (4 * I.nU + 40) := rfl
    have hc4 : cost4 I = 20 + I.k * VC I := by rw [hv]; rfl
    rw [hc4]; omega
end RD
theorem rphase_spec' (I : FourBlockIP.FPT.Supplement.FairMatchingInstance) : Triple rphase (St4 I) (St5 I) (cost4 I) :=
  RD.rphase_spec' I
end FourBlockIP.FPT.T13
end
namespace FourBlockIP.FPT.T13
open FourBlockIP.FPT FourBlockIP.FPT.Supplement
variable (I : FairMatchingInstance)
theorem prologue_spec : Triple prologue (Init I) (St1 I) (cost0 I) := prologue_spec' I
theorem header_spec : Triple header (St1 I) (St2 I) (cost1) := header_spec' I
theorem xphase_spec : Triple xphase (St2 I) (St3 I) (cost2 I) := xphase_spec' I
theorem pphase_spec : Triple pphase (St3 I) (St4 I) (cost3 I) := pphase_spec' I
theorem rphase_spec : Triple rphase (St4 I) (St5 I) (cost4 I) := rphase_spec' I
theorem ephase_spec : Triple ephase (St5 I) (Final I) (cost5 I) := ephase_spec' I
theorem mainProg_spec :
    Triple mainProg (Init I) (Final I)
      (cost0 I + (cost1 + (cost2 I + (cost3 I + (cost4 I + (cost5 I + 0)))))) := by
  unfold mainProg seqL
  simp only [List.foldr]
  exact (prologue_spec I).seq ((header_spec I).seq ((xphase_spec I).seq
    ((pphase_spec I).seq ((rphase_spec I).seq ((ephase_spec I).seq Triple.skip)))))
end FourBlockIP.FPT.T13
namespace FourBlockIP.FPT.T13
open FourBlockIP.FPT FourBlockIP.FPT.Supplement
theorem compile_length : ∀ (s : Stmt) (pc : ℕ), (s.compile pc).length = s.len := by
  intro s
  induction s with
  | skip => intro pc; rfl
  | op o => intro pc; rfl
  | seq s t ihs iht => intro pc; simp [Stmt.compile, Stmt.len, ihs, iht]
  | ite a b s t ihs iht => intro pc; simp [Stmt.compile, Stmt.len, ihs, iht]; omega
  | loop a b s ih => intro pc; simp [Stmt.compile, Stmt.len, ih]
def theProg : Program := mainProg.compile 0 ++ [Instr.halt]
theorem theProg_codeAt : CodeAt theProg 0 (mainProg.compile 0) := by
  intro i h
  simp only [theProg, zero_add]
  rw [List.getElem?_append_left h]
  simp [h]
theorem theProg_halt : theProg[mainProg.len]? = some Instr.halt := by
  unfold theProg
  rw [List.getElem?_append_right (by rw [compile_length])]
  simp [compile_length]
theorem len_le_encLength (l : List ℤ) :
    l.length ≤ (l.map fun z => Nat.size z.natAbs + 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp; omega
theorem poly_bound (K n C L M : ℕ) (hn : n ≤ M) (hC : C ≤ M) (hL : L ≤ M) (h1 : 1 ≤ M) :
    (8 * L + 200) + (40 + ((100 + 4 * (K * n * (C + 3) + 1) + K * (C + 1) * (8 * n + 40)) +
      ((20 + n * (20 + 40 * K)) + ((20 + K * (60 + (n + 1) * (20 + C * (40 + (n + 1) * (4 * n + 20)))
        + (n + 1) * (4 * n + 40))) + ((40 + K * (C + 1) * (4 * n + 20)) + 0)))))
      ≤ 5000 * (K + 1) * M ^ 4 := by
  have step1 : (8 * L + 200) + (40 + ((100 + 4 * (K * n * (C + 3) + 1) + K * (C + 1) * (8 * n + 40)) +
      ((20 + n * (20 + 40 * K)) + ((20 + K * (60 + (n + 1) * (20 + C * (40 + (n + 1) * (4 * n + 20)))
        + (n + 1) * (4 * n + 40))) + ((40 + K * (C + 1) * (4 * n + 20)) + 0)))))
      ≤ (8 * M + 200) + (40 + ((100 + 4 * (K * M * (M + 3) + 1) + K * (M + 1) * (8 * M + 40)) +
      ((20 + M * (20 + 40 * K)) + ((20 + K * (60 + (M + 1) * (20 + M * (40 + (M + 1) * (4 * M + 20)))
        + (M + 1) * (4 * M + 40))) + ((40 + K * (M + 1) * (4 * M + 20)) + 0))))) := by
    gcongr
  refine le_trans step1 ?_
  have m1 : M ≤ M ^ 4 := by
    calc M = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ 4 := Nat.pow_le_pow_right h1 (by norm_num)
  have m2 : M ^ 2 ≤ M ^ 4 := Nat.pow_le_pow_right h1 (by norm_num)
  have m3 : M ^ 3 ≤ M ^ 4 := Nat.pow_le_pow_right h1 (by norm_num)
  have m0 : 1 ≤ M ^ 4 := Nat.one_le_pow _ _ h1
  have k1 : K * M ≤ K * M ^ 4 := Nat.mul_le_mul_left K m1
  have k2 : K * M ^ 2 ≤ K * M ^ 4 := Nat.mul_le_mul_left K m2
  have k3 : K * M ^ 3 ≤ K * M ^ 4 := Nat.mul_le_mul_left K m3
  have k0 : K ≤ K * M ^ 4 := by simpa using Nat.mul_le_mul_left K m0
  ring_nf
  nlinarith [m1, m2, m3, m0, k1, k2, k3, k0]
end FourBlockIP.FPT.T13
open FourBlockIP.FPT FourBlockIP.FPT.Supplement FourBlockIP.FPT.T13 in
theorem solution : ∃ P : Program, ∃ f : ℕ → ℕ, Computable f ∧ ∃ c : ℕ,
    ∀ I : FairMatchingInstance, ∃ t,
      let st := run P noOracle I.encode [] t
      halted P st = true ∧ st.cost ≤ f I.k * I.encLength ^ c ∧
        (I.IsYes → output st = [1]) ∧ (¬ I.IsYes → output st = [0]) := by
  refine ⟨theProg, fun k => 80000 * (k + 1), ?_, 4, ?_⟩
  · exact (Primrec.nat_mul.comp (Primrec.const 80000) Primrec.succ).to_comp
  intro I
  obtain ⟨σ', c, hexec, hfin, hc⟩ := mainProg_spec I _ rfl
  obtain ⟨n, hn⟩ := compile_correct theProg noOracle hexec 0 theProg_codeAt
    (initState I.encode []) rfl rfl
  refine ⟨n, ?_⟩
  rw [run_eq_iterate, hn]
  have hσ0 : σ' 0 = 1 := hfin.1
  have hout : ∀ st : State, st.reg = σ' → output st = [σ' 1] := by
    intro st hst
    simp [output, readBlock, hst, hσ0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [halted, theProg_halt]
  · show (initState I.encode []).cost + c ≤ 80000 * (I.k + 1) * I.encLength ^ 4
    simp only [initState, zero_add]
    have hL := Ln_ge I
    have hLE : Ln I ≤ I.encLength := len_le_encLength I.encode
    have hlen := encode_length I
    have hb := poly_bound I.k I.nU I.nC (Ln I) (Ln I + 1) (by omega) (by omega) (by omega) (by omega)
    have hM : Ln I + 1 ≤ 2 * I.encLength := by omega
    have hM4 : (Ln I + 1) ^ 4 ≤ (2 * I.encLength) ^ 4 := Nat.pow_le_pow_left hM 4
    unfold cost0 cost1 cost2 cost3 cost4 cost5 Tn at hc
    calc c ≤ 5000 * (I.k + 1) * (Ln I + 1) ^ 4 := le_trans hc hb
      _ ≤ 5000 * (I.k + 1) * (2 * I.encLength) ^ 4 := Nat.mul_le_mul_left _ hM4
      _ = 80000 * (I.k + 1) * I.encLength ^ 4 := by ring
  · intro hyes
    rw [hout _ rfl, hfin.2, if_pos ((decide_iff I).2 hyes)]
  · intro hno
    rw [hout _ rfl, hfin.2, if_neg (fun h => hno ((decide_iff I).1 h))]
