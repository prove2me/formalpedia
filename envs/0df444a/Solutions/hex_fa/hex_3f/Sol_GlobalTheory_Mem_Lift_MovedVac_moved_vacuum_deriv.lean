-- Prove2me | solution 1 for GlobalTheory.Mem.Lift.MovedVac.moved_vacuum_deriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:08:36.383481+00:00
-- url     : https://prove2.me/submissions/f4a13424-cfac-498f-9e98-0ddc39d3a9d8

import Mathlib
import Definitions.hex_47.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsQuadOfPlane
import Definitions.hex_89.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionUnitaryGroupHermitian
import Definitions.hex_37.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergSmoothOfWeakDerivativeClosedSet
import Definitions.hex_c8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionOfGaussianPairings
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_45.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeisenbergSmoothVectorDerivativeCalculus
import Definitions.hex_de.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtLineDH
import Definitions.hex_31.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FderivCompress
import Definitions.hex_6b.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FderivEqQuadComm
import Definitions.hex_34.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MovedVacuumDeriv
import Theorems.hex_ef.hex_ad.Thm_GlobalTheory_Mem_Lift_MovedVac_omL_self
import Theorems.hex_2a.hex_aa.Thm_GlobalTheory_Mem_Lift_MovedVac_norm_sub_le
import Theorems.hex_73.hex_22.Thm_GlobalTheory_Mem_Lift_MovedVac_integral_quad
import Theorems.hex_43.hex_31.Thm_GlobalTheory_Mem_Lift_VacBd_vacuum_bound
import Theorems.hex_39.hex_14.Thm_GlobalTheory_Mem_Lift_fderiv_eq_quad_comm
import Theorems.hex_fb.hex_ef.Thm_GlobalTheory_RealWeil_Good_sm
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist
import Theorems.hex_c7.hex_62.Thm_GlobalTheory_RealWeil_Osc_good_proj
import Theorems.hex_4d.hex_40.Thm_GlobalTheory_RealWeil_Osc_integrable_pow_gau
import Theorems.hex_6b.hex_27.Thm_GlobalTheory_RealWeil_Osc_proj_proj
import Theorems.hex_69.hex_9b.Thm_GlobalTheory_RealWeil_proj_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Matrix GlobalTheory.RealWeil GlobalTheory.Mem.Lift
open scoped RealInnerProductSpace ContDiff Real ComplexOrder Topology
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Lift GlobalTheory.Mem.Lift.MovedVac
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] {J : V ≃ₗᵢ[ℝ] V}
  {ρ : V → B →L[ℂ] B}
set_option linter.unusedSectionVars false
namespace GlobalTheory.Mem.Lift.MovedVac
theorem _root_.solution : ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] (J : V ≃ₗᵢ[ℝ] V) (ρ : V → B →L[ℂ] B), (∀ x, J (J x) = -x) → ∀ h : IsHeis (omJ J) ρ, ∀ (a : ℝ → V →L[ℝ] V) (X : V →L[ℝ] V), a 0 = 1 → HasDerivAt a X 0 → (∀ t x y, omJ J (a t x) (a t y) = omJ J x y) → ∀ (κ : Type) [Fintype κ] (c : κ → ℂ) (p q : κ → V), IsQuadOf (omJ J) X c p q → (∃ C : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, ‖(∫ u, gau u • ρ (a t u) (proj h x)) - proj h x‖ ≤ C * |t| * ‖x‖) ∧ ∃ lam : ℂ, ∀ x, HasDerivAt (fun t : ℝ => ∫ u, gau u • ρ (a t u) (proj h x)) (quad ρ c p q (proj h x) + lam • proj h x) 0 := by
  intro V _ _ _ _ _ B _ _ _ J ρ hJ h a X a0 ha hom κ _ c p q hq
  obtain ⟨⟨C, hC⟩, -, hl⟩ := VacBd.vacuum_bound V B J ρ hJ h
  have sP : ∀ x, Sm ρ (proj h x) := fun x => (Osc.good_proj hJ h x).sm hJ
  obtain ⟨K, hK0, hK⟩ := ha.hasFDerivAt.isBigO_sub.exists_nonneg
  have hK := hK.bound
  simp only [a0, sub_zero, Real.norm_eq_abs] at hK
  set b : V → ℝ := fun u => |C| * K * (‖u‖ ^ 1 * ‖gau u‖) + π * K * ‖proj h‖ * (‖u‖ ^ 2 * ‖gau u‖) with hb
  have bi : Integrable b :=
    ((Osc.integrable_pow_gau 1).const_mul _).add ((Osc.integrable_pow_gau 2).const_mul _)
  have key : ∀ t, ‖a t - 1‖ ≤ K * |t| → ∀ x u,
      ‖gau u • ρ (a t u) (proj h x) - gau u • ρ u (proj h x)‖ ≤ b u * ‖x‖ * |t| := by
    intro t ht x u
    have hz : ‖a t u - u‖ ≤ K * |t| * ‖u‖ := by
      have := (a t - 1).le_opNorm u
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply] at this
      exact this.trans (by gcongr)
    have h1 := norm_sub_le hJ h (sP x) u (a t u - u)
    rw [add_sub_cancel] at h1
    have h2 : ‖dH ρ (a t u - u) (proj h x)‖ ≤ |C| * (K * |t| * ‖u‖) * ‖x‖ :=
      (hC _ _).trans (by gcongr; exact le_abs_self C)
    have h3 : π * (‖u‖ * ‖a t u - u‖) * ‖proj h x‖ ≤ π * (‖u‖ * (K * |t| * ‖u‖)) * (‖proj h‖ * ‖x‖) := by
      gcongr; exact (proj h).le_opNorm x
    rw [← smul_sub, norm_smul]
    calc _ ≤ ‖gau u‖ * (|C| * (K * |t| * ‖u‖) * ‖x‖ + π * (‖u‖ * (K * |t| * ‖u‖)) * (‖proj h‖ * ‖x‖)) := by
          gcongr; linarith
      _ = _ := by simp only [hb]; ring
  refine ⟨⟨∫ u, b u, ?_⟩, ?_⟩
  · filter_upwards [hK] with t ht x
    have i1 : Integrable fun u => gau u • ρ (a t u) (proj h x) := (h.twist (a t) (hom t)).integrable _
    have e : proj h x = ∫ u, gau u • ρ u (proj h x) := (Osc.proj_proj hJ h x).symm
    calc _ = ‖∫ u, (gau u • ρ (a t u) (proj h x) - gau u • ρ u (proj h x))‖ := by
          rw [integral_sub i1 (h.integrable _), ← e]
      _ ≤ ∫ u, b u * ‖x‖ * |t| :=
          norm_integral_le_of_norm_le ((bi.mul_const _).mul_const _) (Filter.Eventually.of_forall (key t ht x))
      _ = _ := by rw [integral_mul_const, integral_mul_const]; ring
  · choose l hl using hl
    refine ⟨-∑ i, c i * l (p i) (q i), fun x => ?_⟩
    have hG : ∀ u, fderiv ℝ (fun u => ρ u (proj h x)) u (X u) =
        quad ρ c p q (ρ u (proj h x)) - ρ u (quad ρ c p q (proj h x)) :=
      GlobalTheory.Mem.Lift.fderiv_eq_quad_comm V B (omL J) ρ (omL_self hJ) h X κ c p q hq _ (sP x)
    obtain ⟨i1, e1⟩ := integral_quad hJ h (sP x) c p q
    have i2 := h.integrable (quad ρ c p q (proj h x))
    have i3 : Integrable fun u => gau u • fderiv ℝ (fun u => ρ u (proj h x)) u (X u) := by
      simp only [hG, smul_sub]; exact i1.sub i2
    have e3 : ∫ u, gau u • fderiv ℝ (fun u => ρ u (proj h x)) u (X u) =
        quad ρ c p q (proj h x) + (-∑ i, c i * l (p i) (q i)) • proj h x := by
      simp only [hG, smul_sub]
      rw [integral_sub i1 i2, e1, Osc.proj_proj hJ, ← proj_apply h, neg_smul, sub_eq_add_neg, Finset.sum_smul]
      simp only [quad, map_sum, map_smul, hl, smul_smul]
    rw [← e3]
    have i4 : Integrable fun u =>
        ContinuousLinearMap.toSpanSingleton ℝ (gau u • fderiv ℝ (fun u => ρ u (proj h x)) u (X u)) :=
      ((ContinuousLinearMap.smulRightL ℝ ℝ B 1).integrable_comp i3)
    have := (hasFDerivAt_integral_of_dominated_loc_of_lip' (𝕜 := ℝ) (μ := volume)
      (F := fun (t : ℝ) (u : V) => gau u • ρ (a t u) (proj h x)) (x₀ := 0)
      (F' := fun u => ContinuousLinearMap.toSpanSingleton ℝ (gau u • fderiv ℝ (fun u => ρ u (proj h x)) u (X u)))
      (bound := fun u => b u * ‖x‖) (s := {t | ‖a t - 1‖ ≤ K * |t|}) hK
      (fun t _ => ((h.twist (a t) (hom t)).integrable _).aestronglyMeasurable)
      ((h.twist (a 0) (hom 0)).integrable _) i4.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u t ht => by
        simpa only [a0, ContinuousLinearMap.one_apply, sub_zero, Real.norm_eq_abs] using key t ht x u)
      (bi.mul_const _) (Filter.Eventually.of_forall fun u => ?_)).2.hasDerivAt
    · rw [ContinuousLinearMap.integral_apply i4] at this
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using this
    · have h2 : HasDerivAt (fun t => a t u) (X u) 0 := by
        simpa using ha.clm_apply (hasDerivAt_const (0 : ℝ) u)
      have h3 := (ContDiff.differentiable (sP x) (by simp) u).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h2
        (by simp [a0])
      exact (h3.const_smul (gau u)).hasFDerivAt
end GlobalTheory.Mem.Lift.MovedVac
