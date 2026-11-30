-- Prove2me | solution 1 for CyclicForrelation.Even.trace_expansion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:21:25.931269+00:00
-- url     : https://prove2.me/submissions/bc04010d-15f0-4721-b19e-5884ac45668f

import Definitions.hex_65.hex_d1.Def_CyclicForrelation_Even_cyclicTrace

namespace CyclicForrelation.Even.Aux_trace_expansion

open Matrix

theorem list_prod_entry {ι : Type} [Fintype ι] [DecidableEq ι] :
    ∀ (k : ℕ) (M : Fin k → Matrix ι ι ℝ) (a b : ι),
      ((List.finRange k).map M).prod a b =
        ∑ y : Fin k → ι, (if (Fin.cons a y : Fin (k + 1) → ι) (Fin.last k) = b then (1 : ℝ) else 0) *
          ∏ j : Fin k, M j ((Fin.cons a y : Fin (k + 1) → ι) j.castSucc) (y j)
  | 0, M, a, b => by
      simp [Matrix.one_apply]
  | k + 1, M, a, b => by
      rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map, Matrix.mul_apply]
      have ih := list_prod_entry k (fun j => M j.succ)
      simp only [Function.comp_def] at ih ⊢
      simp_rw [ih]
      rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => ι)).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      have he : (Fin.consEquiv (fun _ : Fin (k + 1) => ι)) (c, y) = Fin.cons c y := rfl
      simp only [he]
      rw [Fin.prod_univ_succ]
      have h1 : (Fin.cons a (Fin.cons c y : Fin (k + 1) → ι) : Fin (k + 2) → ι) (Fin.last (k + 1)) =
          (Fin.cons c y : Fin (k + 1) → ι) (Fin.last k) := by
        rw [← Fin.succ_last, Fin.cons_succ]
      rw [h1]
      have h2 : ∀ i : Fin k, (Fin.cons a (Fin.cons c y : Fin (k + 1) → ι) : Fin (k + 2) → ι)
          (i.succ.castSucc) = (Fin.cons c y : Fin (k + 1) → ι) i.castSucc := by
        intro i
        rw [← Fin.succ_castSucc, Fin.cons_succ]
      simp only [h2, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
      ring

theorem sv_xor (p q : Bool) : signValue (xor p q) = signValue p * signValue q := by
  cases p <;> cases q <;> simp [signValue]

theorem decide_add (a b : ZMod 2) :
    decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by
  revert a b; decide

theorem prod_sv {α : Type} (s : Finset α) (g : α → ZMod 2) :
    ∏ j ∈ s, signValue (decide (g j = 1)) = signValue (decide (∑ j ∈ s, g j = 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [signValue]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, decide_add, sv_xor]

theorem cycleNext_injective {k : ℕ} : Function.Injective (cycleNext (k := k)) := by
  intro a b h
  have h' := congrArg Fin.val h
  simp only [cycleNext] at h'
  have ha := a.isLt; have hb := b.isLt
  apply Fin.ext
  by_cases h1 : a.val + 1 = k <;> by_cases h2 : b.val + 1 = k
  · omega
  · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h'; omega
  · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h'; omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'; omega

theorem trace_paths {ι : Type} [Fintype ι] [DecidableEq ι] (k : ℕ) (hk : 1 ≤ k)
    (M : Fin k → Matrix ι ι ℝ) :
    Matrix.trace ((List.finRange k).map M).prod =
      ∑ x : Fin k → ι, ∏ j : Fin k, M j (x j) (x (cycleNext j)) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold Matrix.trace
  simp only [Matrix.diag, list_prod_entry]
  rw [Finset.sum_comm]
  have hl : Fin.last (k' + 1) = (Fin.last k').succ := (Fin.succ_last k').symm
  simp only [hl, Fin.cons_succ]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  -- now reindex by x ↦ x ∘ cycleNext
  have hsurj : Function.Surjective (cycleNext (k := k' + 1)) :=
    Finite.injective_iff_surjective.mp cycleNext_injective
  have hinj : Function.Injective (fun x : Fin (k' + 1) → ι => x ∘ cycleNext) :=
    hsurj.injective_comp_right
  have hbij : Function.Bijective (fun x : Fin (k' + 1) → ι => x ∘ cycleNext) :=
    Finite.injective_iff_bijective.mp hinj
  symm
  refine Fintype.sum_bijective _ hbij _ _ (fun x => ?_)
  refine Finset.prod_congr rfl (fun j _ => ?_)
  simp only [Function.comp_apply]
  congr 1
  -- the start point of step j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.castSucc_zero, Fin.cons_zero]
    congr 1
    apply Fin.ext
    simp [cycleNext]
  · rw [← Fin.succ_castSucc, Fin.cons_succ]
    congr 1
    apply Fin.ext
    simp only [cycleNext, Fin.val_succ, Fin.val_castSucc]
    have := i.isLt
    rw [Nat.mod_eq_of_lt (by omega)]

end CyclicForrelation.Even.Aux_trace_expansion

open CyclicForrelation.Even CyclicForrelation.Even.Aux_trace_expansion in
theorem solution (n k : ℕ) (hk : 1 ≤ k) (f : OracleTuple n k) :
    cyclicTrace f = cyclicSum f := by
  have hN : (0 : ℝ) < (cubeSize n : ℝ) := by
    have : 0 < cubeSize n := by unfold cubeSize; positivity
    exact_mod_cast this
  unfold cyclicTrace cyclicOperator cyclicSum
  rw [trace_paths k hk]
  have hentry : ∀ (j : Fin k) (x y : Cube n), (phaseOracle (f j) * hadamard n) x y =
      signValue (f j x) * character x y / Real.sqrt (cubeSize n) := by
    intro j x y
    simp [phaseOracle, hadamard, Matrix.diagonal_mul, mul_div_assoc]
  simp_rw [hentry]
  have hterm : ∀ x : Fin k → Cube n,
      ∏ j : Fin k, signValue (f j (x j)) * character (x j) (x (cycleNext j)) /
          Real.sqrt (cubeSize n) =
        cycleKernel f x / Real.sqrt (cubeSize n) ^ k := by
    intro x
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    unfold cycleKernel
    congr 2
    unfold character characterBit
    exact prod_sv _ _
  simp_rw [hterm]
  rw [← Finset.sum_div]
  have hs : Real.sqrt (cubeSize n) ^ k = (cubeSize n : ℝ) ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    ring_nf
  have hp : (cubeSize n : ℝ) ^ (-(k : ℝ) / 2 - 1) =
      ((cubeSize n : ℝ) ^ ((k : ℝ) / 2))⁻¹ * (cubeSize n : ℝ)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hN, neg_div, Real.rpow_neg hN.le, Real.rpow_neg hN.le,
      Real.rpow_one]
  rw [hs, hp]
  field_simp
