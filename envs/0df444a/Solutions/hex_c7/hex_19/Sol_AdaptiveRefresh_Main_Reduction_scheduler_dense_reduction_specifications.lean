-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_dense_reduction_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T00:59:36.367211+00:00
-- url     : https://prove2.me/submissions/6ea6bb7a-277f-43d7-8228-86d4917a2086

import Definitions.hex_b4.hex_de.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseReduction
import Theorems.hex_b5.hex_ff.Thm_AdaptiveRefresh_Main_Reduction_expander_contraction_specifications
import Theorems.hex_42.hex_39.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sparse_trace

set_option autoImplicit false
open SpectralSparsify.Sampling

namespace AdaptiveRefresh.Main.Reduction

private theorem denseReduction_perm : (∀ {n : ℕ} {ε : ℝ} {G packed ideal : Graph}
    (hG : ValidGraph n G) (hPerm : packed.Perm ideal)
    (hSub : ReweightedSubgraph n G ideal) (hSpec : SpectralApprox n ε G ideal),
    ReweightedSubgraph n G packed ∧ SpectralApprox n ε G packed ∧ packed.length = ideal.length) :=
  expander_contraction_specifications.1

section

open Matrix WeightedSpectralSketch.LowerBound

private lemma pairWeights_symm (n : ℕ) (G : Graph) (u v : Fin n) :
    pairWeights n G u v = pairWeights n G v u := by
  simp only [pairWeights]
  congr 1
  apply List.map_congr_left
  intro e _
  congr 1
  exact propext (by tauto)

private lemma pairWeights_diag_of (n : ℕ) (G : Graph) (hdiag : ∀ e ∈ G, e.u ≠ e.v) (u : Fin n) :
    pairWeights n G u u = 0 := by
  simp only [pairWeights]
  have hzero : ∀ e ∈ G,
      (if (e.u = u.val ∧ e.v = u.val) ∨ (e.v = u.val ∧ e.u = u.val) then e.weight else 0) = 0 := by
    intro e he
    have hne := hdiag e he
    split_ifs with h
    · exfalso
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne (h1.trans h2.symm)
      · exact hne (h2.trans h1.symm)
    · rfl
  rw [List.map_congr_left hzero]
  simp

private lemma pairWeight_slotWeights_eq (n : ℕ) (G : Graph) (hG : ValidGraph n G) :
    pairWeight (slotWeights n G) = pairWeights n G := by
  funext u v
  by_cases huv : u = v
  · subst huv
    simp [pairWeight, pairWeights_diag_of n G (fun e he => (hG.2 e he).2.2.1)]
  · simp [pairWeight, huv, slotWeights]

private lemma lapMat_isSymm {n : ℕ} (w : Fin n → Fin n → ℝ) (hw : ∀ u v, w u v = w v u) :
    (lapMat w).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, lapMat, degMat, adjMat, Matrix.sub_apply,
    Matrix.diagonal_apply, Matrix.of_apply, hw u v]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv, Ne.symm huv]

private lemma dotProduct_lapMat_mulVec_eq_lapForm {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hw : ∀ u v, w u v = w v u) (x : Fin n → ℝ) :
    x ⬝ᵥ (lapMat w *ᵥ x) = lapForm w x := by
  have hL : x ⬝ᵥ (lapMat w *ᵥ x) =
      ∑ u : Fin n, ∑ v : Fin n, (w u v * x u ^ 2 - w u v * x u * x v) := by
    simp only [dotProduct, Matrix.mulVec, lapMat, degMat, adjMat, Matrix.sub_apply,
      Matrix.diagonal_apply, Matrix.of_apply, wDegree]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hdiag : (∑ v : Fin n, (if u = v then ∑ z : Fin n, w u z else 0) * x v) =
        (∑ v : Fin n, w u v) * x u := by
      simp [Finset.sum_ite_eq]
    have hsplit : (∑ v : Fin n, ((if u = v then ∑ z : Fin n, w u z else 0) - w u v) * x v) =
        (∑ v : Fin n, (if u = v then ∑ z : Fin n, w u z else 0) * x v) -
          ∑ v : Fin n, w u v * x v := by
      simp [sub_mul, Finset.sum_sub_distrib]
    rw [hsplit, hdiag, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
  have hswap : (∑ u : Fin n, ∑ v : Fin n, w u v * x v ^ 2) =
      ∑ u : Fin n, ∑ v : Fin n, w u v * x u ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [hw u v]
  have hR : lapForm w x =
      (1 / 2) * ((∑ u : Fin n, ∑ v : Fin n, w u v * x u ^ 2) -
        2 * (∑ u : Fin n, ∑ v : Fin n, w u v * x u * x v) +
        ∑ u : Fin n, ∑ v : Fin n, w u v * x v ^ 2) := by
    simp only [lapForm]
    congr 1
    have hexp : ∀ u v : Fin n, w u v * (x u - x v) ^ 2 =
        w u v * x u ^ 2 - 2 * (w u v * x u * x v) + w u v * x v ^ 2 := fun u v => by ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hL, hR, hswap]
  simp only [Finset.sum_sub_distrib]
  ring

private theorem spectralApprox_iff_energy {n : ℕ} {ε : ℝ} {G H : Graph}
    (hG : ValidGraph n G) :
    SpectralApprox n ε G H ↔ ∀ x : Fin n → ℝ,
      (1 - ε) * weightedEnergy n G x ≤ weightedEnergy n H x ∧
      weightedEnergy n H x ≤ (1 + ε) * weightedEnergy n G x := by
  unfold SpectralApprox WeightedSpectralSketch.LowerBound.IsSpectralApprox
  have hs : (lapMat (pairWeights n H)).IsSymm := lapMat_isSymm _ (pairWeights_symm n H)
  simp only [hs, true_and, laplacian, laplacianForm, pairWeight_slotWeights_eq n G hG,
    dotProduct_lapMat_mulVec_eq_lapForm _ (pairWeights_symm n H), weightedEnergy]

end

private theorem exact_weighted_sparsifier {n : ℕ} {ε : ℝ} {G out : Graph} (hε : 0 ≤ ε)
    (hg : ValidGraph n G) (hp : out.Perm G) :
    ReweightedSubgraph n G out ∧ SpectralApprox n ε G out ∧ out.length = G.length := by
  apply denseReduction_perm hg hp
  · refine ⟨hg.1, ?_⟩
    intro e member
    obtain ⟨hu, hv, hne, hw⟩ := hg.2 e member
    exact ⟨hu, hv, hne, hw.le, e, member, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · apply (spectralApprox_iff_energy hg).mpr
    intro x
    have nonneg : 0 ≤ weightedEnergy n G x := by
      unfold weightedEnergy lapForm
      apply mul_nonneg (by norm_num)
      refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
      apply mul_nonneg _ (sq_nonneg _)
      unfold pairWeights
      apply List.sum_nonneg
      intro w member
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp member
      split
      · exact (hg.2 e he).2.2.2.le
      · exact le_rfl
    constructor <;> nlinarith [mul_nonneg hε nonneg]

private theorem zeroGraph_nil (G : Graph) (h : ValidGraph 0 G) : G = [] := by
  cases G with
  | nil => rfl
  | cons e es => exact False.elim (Nat.not_lt_zero _ (h.2 e (by simp)).1)

def exactSparseBounds : ResourceBounds := ⟨1, 100, 100, 0, 0, 0, 0, 0, 0⟩

theorem positive_exactSparseBounds : PositiveBounds exactSparseBounds := by
  norm_num [PositiveBounds, exactSparseBounds]

/-- The sparse branch of the existing fully dynamic program works for any
dense-branch payload and for every tape. It uses the original packed RAM
run, so neither the decomposition nor any child is needed when `m ≤ n`. -/
theorem exact_sparse_success (child : OnlineProgram) {n m T : ℕ}
    {ε : ℝ} (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (hε : 0 ≤ ε)
    (hSparse : n = 0 ∨ m ≤ n) (hG : ValidGraph n G) (hCap : G.length ≤ m) :
    Successful (unweightedSchedulerProgram child) exactSparseBounds n m 0 T ε G false S
      (SpectralApprox n ε) ω := by
  obtain ⟨k, first, rest, hDone, hOut, hInit, hFrames⟩ :=
    scheduler_sparse_trace 0 n m T child ε G S ω hSparse hG hCap
  refine ⟨k, hDone, first, rest, hOut, ?_, ?_⟩
  · simp only [initBudget, exactSparseBounds, pow_zero, mul_one]
    exact_mod_cast hInit
  · intro j o ho
    obtain ⟨hValid, hLen, hPerm, hWork⟩ := hFrames j o ho
    obtain ⟨hSub, hSpec, hOutLen⟩ := exact_weighted_sparsifier hε hValid hPerm
    refine ⟨hSub, hSpec, ?_, ?_⟩
    · have hSmall : o.G.length ≤ n := by
        rcases hSparse with hn | hm
        · subst n
          simp [zeroGraph_nil o.G hValid]
        · exact hLen.trans hm
      simp only [sizeBudget, exactSparseBounds, pow_zero, one_mul, mul_one]
      exact_mod_cast hOutLen ▸ hSmall
    · simp only [updateBudget, exactSparseBounds, pow_zero, mul_one]
      apply sub_le_iff_le_add'.mpr
      exact_mod_cast hWork

private def includeSparseBounds (B : ResourceBounds) : ResourceBounds :=
  { B with sizeConstant := max 1 B.sizeConstant
           initConstant := max 100 B.initConstant
           updateConstant := max 100 B.updateConstant }

private theorem scaled_budget_mono {c C x L E : ℝ} {l a l' a' : ℕ}
    (hc : 0 ≤ c) (hC : c ≤ C) (hx : 0 ≤ x) (hL : 1 ≤ L) (hE : 1 ≤ E)
    (hl : l ≤ l') (ha : a ≤ a') :
    c * x * L ^ l * E ^ a ≤ C * x * L ^ l' * E ^ a' := by
  have hL0 : 0 ≤ L := by linarith
  have hE0 : 0 ≤ E := by linarith
  have hC0 := hc.trans hC
  have hBase := mul_le_mul_of_nonneg_right hC hx
  have hLog := mul_le_mul hBase (pow_le_pow_right₀ hL hl)
    (pow_nonneg hL0 _) (mul_nonneg hC0 hx)
  exact mul_le_mul hLog (pow_le_pow_right₀ hE ha) (pow_nonneg hE0 _)
    (mul_nonneg (mul_nonneg hC0 hx) (pow_nonneg hL0 _))

private theorem successfulOnInputs_mono_bounds {P : OnlineProgram} {B B' : ResourceBounds}
    {n m b T : ℕ} {ε : ℝ} {G : Graph} {S : Strategy} {ω : ℕ → ℝ}
    (hInit : initBudget B n m ε ≤ initBudget B' n m ε)
    (hSize : sizeBudget B n m ε ≤ sizeBudget B' n m ε)
    (hUpdate : ∀ j, updateBudget B m j ε ≤ updateBudget B' m j ε)
    (h : SuccessfulOnInputs P B n m b T ε G false S UnweightedInput ω) :
    SuccessfulOnInputs P B' n m b T ε G false S UnweightedInput ω := by
  obtain ⟨k, hd, first, rest, hOut, hWork, hFrames⟩ := h
  refine ⟨k, hd, first, rest, hOut, hWork.trans hInit, ?_⟩
  intro j o ho
  obtain ⟨hSub, hSpec, hLen, hCost⟩ := hFrames j o ho
  exact ⟨hSub, hSpec, hLen.trans hSize, hCost.trans (hUpdate j)⟩

/-- Reduce the unweighted milestone to the dense scheduler. The sparse
inputs are solved by the existing exact RAM branch on every tape. -/
theorem fullyDynamicUnweighted_of_dense (hDense : DenseUnweightedScheduler) :
    FullyDynamicUnweighted := by
  intro h c hc
  obtain ⟨dense, B, hB, hRun⟩ := hDense h c hc
  refine ⟨unweightedSchedulerProgram dense, includeSparseBounds B, ?_, ?_⟩
  · obtain ⟨hs, hi, hu⟩ := hB
    unfold PositiveBounds includeSparseBounds
    exact ⟨hs.trans_le (le_max_right _ _), hi.trans_le (le_max_right _ _),
      hu.trans_le (le_max_right _ _)⟩
  · intro n m T ε G S hp he hG hCap hWeight hUnit hT hS
    have hLog : 1 ≤ logCapacity m := by
      unfold logCapacity
      have hlog0 : 0 ≤ Real.log (max 2 m : ℕ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ max 2 m by omega))
      linarith
    have hInv : 1 ≤ ε⁻¹ := by
      rw [inv_eq_one_div]
      exact (le_div_iff₀ hp).mpr (by linarith)
    by_cases hSparse : n = 0 ∨ m ≤ n
    · have hInit : initBudget exactSparseBounds n m ε ≤ initBudget (includeSparseBounds B) n m ε :=
        scaled_budget_mono positive_exactSparseBounds.2.1.le (le_max_left _ _) (by positivity) hLog hInv
          (Nat.zero_le _) (Nat.zero_le _)
      have hSize : sizeBudget exactSparseBounds n m ε ≤ sizeBudget (includeSparseBounds B) n m ε :=
        scaled_budget_mono positive_exactSparseBounds.1.le (le_max_left _ _) (by positivity) hLog hInv
          (Nat.zero_le _) (Nat.zero_le _)
      have hUpdate (j : ℕ) : updateBudget exactSparseBounds m j ε ≤ updateBudget (includeSparseBounds B) m j ε :=
        scaled_budget_mono positive_exactSparseBounds.2.2.le (le_max_left _ _) (by positivity) hLog hInv
          (Nat.zero_le _) (Nat.zero_le _)
      have hAll (ω : ℕ → ℝ) : SuccessfulOnInputs (unweightedSchedulerProgram dense)
          (includeSparseBounds B) n m 0 T ε G false S UnweightedInput ω := by
        obtain ⟨k, hd, first, rest, hOut, hWork, hFrames⟩ :=
          exact_sparse_success dense G S ω hp.le hSparse hG hCap
        have hExact := show SuccessfulOnInputs (unweightedSchedulerProgram dense)
            exactSparseBounds n m 0 T ε G false S UnweightedInput ω from
          ⟨k, Or.inl hd, first, rest, hOut, hWork, hFrames⟩
        exact successfulOnInputs_mono_bounds hInit hSize hUpdate hExact
      simp only [hAll, Set.ofPred_true, MeasureTheory.measure_univ]
      unfold successLowerBound
      calc
        _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal
          (sub_le_self _ (Real.rpow_nonneg (by positivity) _))
        _ = _ := ENNReal.ofReal_one
    · have hN : 0 < n := by omega
      have hM : n < m := by omega
      have hInit : initBudget B n m ε ≤ initBudget (includeSparseBounds B) n m ε :=
        scaled_budget_mono hB.2.1.le (le_max_right _ _) (by positivity) hLog hInv le_rfl le_rfl
      have hSize : sizeBudget B n m ε ≤ sizeBudget (includeSparseBounds B) n m ε :=
        scaled_budget_mono hB.1.le (le_max_right _ _) (by positivity) hLog hInv le_rfl le_rfl
      have hUpdate (j : ℕ) : updateBudget B m j ε ≤ updateBudget (includeSparseBounds B) m j ε :=
        scaled_budget_mono hB.2.2.le (le_max_right _ _) (by positivity) hLog hInv le_rfl le_rfl
      exact (hRun n m T ε G S hN hM hp he hG hCap hWeight hUnit hT hS).trans
        (MeasureTheory.measure_mono (fun _ h => successfulOnInputs_mono_bounds hInit hSize hUpdate h))

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
    (DenseUnweightedScheduler → FullyDynamicUnweighted) ∧
    (∀ {n : ℕ} {ε : ℝ} {G H : Graph}, ValidGraph n G →
      (SpectralApprox n ε G H ↔ ∀ x : Fin n → ℝ,
        (1 - ε) * weightedEnergy n G x ≤ weightedEnergy n H x ∧
        weightedEnergy n H x ≤ (1 + ε) * weightedEnergy n G x)) :=
  ⟨@fullyDynamicUnweighted_of_dense, @spectralApprox_iff_energy⟩

#print axioms solution
