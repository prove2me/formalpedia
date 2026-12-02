-- Prove2me | solution 1 for GlobalTheory.SW.theta_holomorphic_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:06:40.968165+00:00
-- url     : https://prove2.me/submissions/90222fd4-7e36-4735-a3f3-d499750d4578

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MatRmulUnipMulHeadProj
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumPrincipalTorusAtOrthonormalFrame
import Definitions.hex_a7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SummableNormSiegelThetaSeriesTerms
import Definitions.hex_b3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionPreservesThetaAndInnerProduct
import Definitions.hex_8c.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaCharacteristicsIffTestFunctionThetaSeriesStatement
import Definitions.hex_bc.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthogonalFrameDomain
import Definitions.hex_2a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaSeriesTestFunctionHolomorphicWeight
import Theorems.hex_17.hex_6e.Thm_GlobalTheory_SW_ThetaHol_differentiable_thA
import Theorems.hex_ad.hex_4a.Thm_GlobalTheory_SCV_analyticOnNhd_of_differentiable
import Theorems.hex_1c.hex_f0.Thm_GlobalTheory_SW_wG_laws
import Theorems.hex_92.hex_92.Thm_GlobalTheory_T_thetaCharacteristics_iff_testFunction_thetaSeries
import Theorems.hex_b1.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_FD_OrthogonalFrameDomain_rmul_mem_dom
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW
namespace GlobalTheory.SW
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g q0 : ℕ) (hr : X.p0 + q0 = r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → ∀ (c : X.Ψ → Fin q0 → ℕ) (c' : X.Ψ → Fin X.p0 → ℕ) (φ : TF n g), IsSB φ → ∀ P ∈ Harm.rowHighest ℂ c c', DifferentiableOn ℂ (thP X hr bas idx φ P) X.dom ∧ (∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ r, thP X hr bas idx φ P (rmul x b) = bchar (wtOf X hr c c' n) b * thP X hr bas idx φ P x) ∧ (∀ γ, IsUn X γ → ∀ x ∈ X.dom, thP X hr bas idx (wG X bas idx γ φ) P (lact γ x) = thP X hr bas idx φ P x) ∧ ∀ x ∈ X.dom, AnalyticOnNhd ℂ (thA X bas idx φ x) Set.univ := by
  intro E _ _ _ r X g q0 hr bas idx n hs hn c c' φ hφ P hP
  obtain ⟨m, a, b, t, ht⟩ := (GlobalTheory.T.thetaCharacteristics_iff_testFunction_thetaSeries E r X g q0 hr bas idx n hs hn).2 φ hφ
  have hH := Harm.isHarmonic_of_mem_rowHighest hP
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hd : DifferentiableOn ℂ (fun x => ∑ j, t j * thFr X hr bas idx n
        (fun k i => (a j k i : ℝ)) (fun k i => (b j k i : ℝ)) P x) X.dom :=
      DifferentiableOn.fun_sum fun j _ => (differentiableOn_thFr idx hs hr n _ _ hH).const_mul (t j)
    exact hd.congr fun x hx => ht P x hx
  · intro x hx u hu
    have hxu := ReciprocityTheory.ChartRestriction.G.FD.OrthogonalFrameDomain.rmul_mem_dom X hx hu
    rw [ht P _ hxu, ht P x hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [thFr_rmul idx hr _ _ hs hP hx hu]
    ring
  · intro γ hγ x hx
    unfold thP
    rw [(wG_laws E r X g bas idx n hs hn γ hγ φ hφ).2.1 x hx]
  · intro x hx
    exact GlobalTheory.SCV.analyticOnNhd_of_differentiable (ThetaHol.differentiable_thA idx hs hφ hx) _
end GlobalTheory.SW
