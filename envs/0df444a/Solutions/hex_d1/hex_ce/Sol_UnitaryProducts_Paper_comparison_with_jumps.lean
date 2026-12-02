-- Prove2me | solution 1 for UnitaryProducts.Paper.comparison_with_jumps
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:36:09.8848+00:00
-- url     : https://prove2.me/submissions/0173b0cb-a97d-4625-9408-dd5c325d3278

module
public import Definitions.hex_64.hex_3d.Def_UnitaryProducts_Comparison_SpectralWidth
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
public import Definitions.hex_5b.hex_25.Def_UnitaryProducts_Evolution_RegulatedComparison
public import Theorems.hex_3e.hex_a7.Thm_UnitaryProducts_Prose_regulated_sub
public import Theorems.hex_73.hex_1a.Thm_UnitaryProducts_Paper_integral_eq_piecewise_sub
public import Theorems.hex_a6.hex_4e.Thm_UnitaryProducts_Paper_hasDerivAt_corrected_product
public import Theorems.hex_4e.hex_6a.Thm_UnitaryProducts_Paper_regulated_corrected_product_derivative
public import Theorems.hex_d4.hex_39.Thm_UnitaryProducts_Paper_residual_display_chain
public import Theorems.hex_f0.hex_1a.Thm_UnitaryProducts_Regulated_intervalIntegrable_on
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_f4.hex_6b.Thm_UnitaryProducts_isHermitian_of_unitary_solution
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real MeasureTheory Matrix Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution {a b : ℝ}
    (m : ℕ) (p : ℕ → ℝ) (hp : Monotone p) (ha : p 0 = a) (hb : p (m + 1) = b)
    (K G U V R : ℝ → 𝕄) (Y : ℕ → ℝ → 𝕄) (S : Set ℝ) (hS : S.Countable)
    (hU : IsEvolution K U a b) (hV : IsEvolution G V a b)
    (hRi : IntervalIntegrable R volume a b)
    (hYc : ∀ j ≤ m, ContinuousOn (Y j) (Icc (p j) (p (j + 1))))
    (hYd : ∀ j ≤ m, ∀ t ∈ Ioo (p j) (p (j + 1)), t ∉ S →
      HasDerivAt (Y j) (K t - G t - I • (K t * Y j t - Y j t * G t) - R t) t) :
    star (U b) * V b - 1 = (∫ t in a..b, I • (star (U t) * R t * V t)) +
      I • (star (U b) * Y m b * V b - Y 0 a) -
      I • ∑ j ∈ Finset.range m,
        star (U (p (j + 1))) * (Y (j + 1) (p (j + 1)) - Y j (p (j + 1))) *
          V (p (j + 1)) := by
  classical
  -- With regulated generators, follow the paper's separate Duhamel and correction integrals.
  -- Otherwise integrate their difference directly; only the residual must be integrable.
  by_cases hreg : IsRegulated K a b ∧ IsRegulated G a b
  · obtain ⟨hKr, hGr⟩ := hreg
    have hab : a ≤ b := ha ▸ hb ▸ hp (Nat.zero_le (m + 1))
    let D := fun t ↦ I • (star (U t) * (K t - G t) * V t)
    let C := fun t ↦ I • (star (U t) * R t * V t)
    have hDi := (regulated_corrected_product_derivative hKr hGr hU.1 hV.1
      (Y := fun _ ↦ 0) continuousOn_const (Prose.regulated_sub hKr hGr)
      |>.intervalIntegrable_on hab |>.smul I)
    simp only [mul_zero, zero_mul, sub_self, smul_zero, add_zero, Pi.smul_def] at hDi
    have hCi : IntervalIntegrable C volume a b :=
      ((hRi.continuousOn_mul (by simpa only [uIcc_of_le hab] using hU.1.star)).mul_continuousOn
        (by simpa only [uIcc_of_le hab] using hV.1)).smul I
    have hd {H W : ℝ → 𝕄} (hW : IsEvolution H W a b) :=
      hW.2.2.2.imp fun S hS ↦ And.intro hS.1 (fun t (ht : t ∈ Ioo a b) hn ↦
        (hS.2 t (Ioo_subset_Icc_self ht) hn).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    obtain ⟨SU, hSU, hUd⟩ := hd hU
    obtain ⟨SV, hSV, hVd⟩ := hd hV
    have hK t ht hn := isHermitian_of_unitary_solution (hUd t ht hn)
      (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) hU.2.2.1)
    have hE : (S ∪ SU ∪ SV).Countable := (hS.union hSU).union hSV
    -- Integrate d(U†V)/dt away from the combined countable exceptional set.
    have hD := integral_eq_of_hasDerivAt_off_countable_of_le
      (fun t ↦ star (U t) * V t) D hab hE (hU.1.star.mul hV.1) (fun t ht ↦ by
        simpa only [mul_one, one_mul, zero_add, mul_smul_comm, smul_mul_assoc] using
          hasDerivAt_corrected_product (hK t ht.1 (fun h ↦ ht.2 (Or.inl (Or.inr h))))
            (hUd t ht.1 (fun h ↦ ht.2 (Or.inl (Or.inr h))))
            (hVd t ht.1 (fun h ↦ ht.2 (Or.inr h))) (hasDerivAt_const t (1 : 𝕄))) hDi
    have hpiece (j : ℕ) (hj : j ≤ m) : Icc (p j) (p (j + 1)) ⊆ Icc a b :=
      Icc_subset_Icc (ha ▸ hp (Nat.zero_le _)) (hb ▸ hp (Nat.add_le_add_right hj 1))
    -- Integrate each corrected product and collect its interior endpoints into the jump sum.
    have he := integral_eq_piecewise_sub m p hp
      (fun j t ↦ I • (star (U t) * Y j t * V t)) (fun t ↦ D t - C t) _ hE
      (fun j hj ↦ (((hU.1.mono (hpiece j hj)).star.mul (hYc j hj)).mul
        (hV.1.mono (hpiece j hj))).const_smul I) (fun j hj t ht hn ↦ ?_)
      (by simpa only [ha, hb] using hDi.sub hCi)
    · -- Use U(a) = V(a) = 1 and regroup the integrated identity.
      rw [ha, hb, intervalIntegral.integral_sub hDi hCi, hD] at he
      simp only [hU.2.1, hV.2.1, star_one, one_mul, mul_one, smul_sub,
        Finset.smul_sum, mul_sub, sub_mul] at he ⊢
      linear_combination (norm := abel) he
    -- Discharge the deferred derivative goal using (2.2); hn excludes S, SU and SV.
    have ht' : t ∈ Ioo a b := ⟨(ha ▸ hp (Nat.zero_le j)).trans_lt ht.1,
      ht.2.trans_le (hb ▸ hp (show j + 1 ≤ m + 1 by omega))⟩
    have hc := hasDerivAt_corrected_product (hK t ht' (fun h ↦ hn (Or.inl (Or.inr h))))
      (hUd t ht' (fun h ↦ hn (Or.inl (Or.inr h)))) (hVd t ht' (fun h ↦ hn (Or.inr h)))
      (hYd j hj t ht (fun h ↦ hn (Or.inl (Or.inl h))))
    refine ((hc.const_smul I).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    symm
    have he := residual_display_chain (K t) (G t) (U t) (V t) (Y j t)
      (K t - G t - I • (K t * Y j t - Y j t * G t) - R t)
    simpa only [sub_sub (K t - G t), sub_sub_cancel, add_sub_cancel_left] using
      sub_eq_of_eq_add' (he.1.trans (he.2.1.trans he.2.2))
  have hab : a ≤ b := ha ▸ hb ▸ hp (Nat.zero_le (m + 1))
  let C := fun t ↦ I • (star (U t) * R t * V t)
  have hCi : IntervalIntegrable C volume a b :=
    ((hRi.continuousOn_mul (by simpa only [uIcc_of_le hab] using hU.1.star)).mul_continuousOn
      (by simpa only [uIcc_of_le hab] using hV.1)).smul I
  have hd {H W : ℝ → 𝕄} (hW : IsEvolution H W a b) :=
    hW.2.2.2.imp fun S hS ↦ And.intro hS.1 (fun t (ht : t ∈ Ioo a b) hn ↦
      (hS.2 t (Ioo_subset_Icc_self ht) hn).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  obtain ⟨⟨SU, hSU, hUd⟩, SV, hSV, hVd⟩ := And.intro (hd hU) (hd hV)
  have hK t ht hn := isHermitian_of_unitary_solution (hUd t ht hn)
    (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) hU.2.2.1)
  have hE : (S ∪ SU ∪ SV).Countable := (hS.union hSU).union hSV
  have hpiece (j : ℕ) (hj : j ≤ m) : Icc (p j) (p (j + 1)) ⊆ Icc a b :=
    Icc_subset_Icc (ha ▸ hp (Nat.zero_le _)) (hb ▸ hp (Nat.add_le_add_right hj 1))
  -- Without separate generator integrals, integrate I U†YⱼV - U†V, whose derivative is -C.
  have he := integral_eq_piecewise_sub m p hp
    (fun j t ↦ I • (star (U t) * Y j t * V t) - star (U t) * V t)
    (fun t ↦ -C t) _ hE
    (by
      intro j hj
      have hu := hU.1.mono (hpiece j hj)
      have hv := hV.1.mono (hpiece j hj)
      exact (((hu.star.mul (hYc j hj)).mul hv).const_smul I).sub (hu.star.mul hv))
    (fun j hj t ht hn ↦ ?_) (by rw [ha, hb]; exact hCi.neg)
  · simp only [ha, hb, intervalIntegral.integral_neg, C, hU.2.1, hV.2.1,
      star_one, one_mul, mul_one, sub_sub_sub_cancel_right,
      ← smul_sub, ← sub_mul, ← mul_sub, ← Finset.smul_sum] at he
    simp only [smul_sub] at he ⊢
    linear_combination (norm := abel) he
  -- Subtract the plain product derivative to discharge the remaining derivative goal.
  have ht' : t ∈ Ioo a b := ⟨(ha ▸ hp (Nat.zero_le j)).trans_lt ht.1,
    ht.2.trans_le (hb ▸ hp (show j + 1 ≤ m + 1 by omega))⟩
  have hu := hUd t ht' (fun h ↦ hn (Or.inl (Or.inr h)))
  have hv := hVd t ht' (fun h ↦ hn (Or.inr h))
  have hk := hK t ht' (fun h ↦ hn (Or.inl (Or.inr h)))
  have hplain : HasDerivAt (fun s ↦ star (U s) * V s)
      (I • (star (U t) * (K t - G t) * V t)) t := by
    simpa only [mul_one, one_mul, zero_add, mul_smul_comm, smul_mul_assoc] using
      hasDerivAt_corrected_product hk hu hv (hasDerivAt_const t (1 : 𝕄))
  have hc := hasDerivAt_corrected_product hk hu hv
    (hYd j hj t ht (fun h ↦ hn (Or.inl (Or.inl h))))
  refine (((hc.const_smul I).sub hplain).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  symm
  have heq := residual_display_chain (K t) (G t) (U t) (V t) (Y j t)
    (K t - G t - I • (K t * Y j t - Y j t * G t) - R t)
  have heq' := sub_eq_of_eq_add' (heq.1.trans (heq.2.1.trans heq.2.2))
  simp only [sub_sub (K t - G t), sub_sub_cancel, add_sub_cancel_left] at heq'
  change -(I • (star (U t) * R t * V t)) = _
  linear_combination (norm := abel) heq'
end UnitaryProducts.Paper
