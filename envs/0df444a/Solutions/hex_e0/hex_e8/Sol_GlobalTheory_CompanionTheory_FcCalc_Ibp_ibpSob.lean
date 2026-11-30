-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FcCalc.Ibp.ibpSob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:50:13.662228+00:00
-- url     : https://prove2.me/submissions/6f52b4c8-0aa2-4ae4-a33f-2ce5d06cdcd6

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_26.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOfContinuousOn
import Definitions.hex_95.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevIntegrationByParts
import Theorems.hex_56.hex_b0.Thm_GlobalTheory_CompanionTheory_FcCalc_Ibp_chi_smooth
import Theorems.hex_36.hex_43.Thm_GlobalTheory_CompanionTheory_FcCalc_Ibp_chi_cpt
import Theorems.hex_8a.hex_b5.Thm_GlobalTheory_CompanionTheory_FcCalc_Ibp_tendsto_chi
import Theorems.hex_f3.hex_22.Thm_GlobalTheory_CompanionTheory_FcCalc_Ibp_tendsto_chi_deriv
import Theorems.hex_75.hex_bf.Thm_GlobalTheory_CompanionTheory_FcCalc_Ibp_lg_bound
import Theorems.hex_c4.hex_f8.Thm_GlobalTheory_CompanionTheory_FcCalc_Ibp_memLp_Rd
import Theorems.hex_1b.hex_fb.Thm_GlobalTheory_CompanionTheory_FcCalc_Ibp_memLp_self
import Theorems.hex_d0.hex_85.Thm_GlobalTheory_CompanionTheory_FcCalc_Ibp_integrable_pair
import Theorems.hex_b8.hex_da.Thm_GlobalTheory_CompanionTheory_FcCalc_Ibp_inner_cls
import Theorems.hex_2e.hex_f2.Thm_GlobalTheory_CompanionTheory_WeightIbp_isOpen_invertible
import Theorems.hex_75.hex_0e.Thm_GlobalTheory_CompanionTheory_WeightIbp_val_mem_invertible
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_CompanionTheory_WeightIbp_weight_ibp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FcCalc GlobalTheory.CompanionTheory.FcCalc.Ibp
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open GlobalTheory.CompanionTheory.WeightIbp (isOpen_invertible val_mem_invertible weight_ibp)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.FcCalc.Ibp
theorem _root_.solution : IbpSob := by
  intro n _ _ μ _ V _ _ hL _ hR f f' hf hf' X
  obtain ⟨C, hC⟩ := lg_bound hL X
  have m0 := memLp_self hf
  have m0' := memLp_self hf'
  have m1 := memLp_Rd hf X
  have m1' := memLp_Rd hf' X
  rw [inner_cls m1 m0', inner_cls m0 m1']
  have iA := integrable_pair m0 m1'
  have iB := integrable_pair m1 m0'
  have iC := integrable_pair m0 m0'
  have tA := tendsto_chi μ hL iA
  have tB := tendsto_chi μ hL iB
  have tC := tendsto_chi_deriv μ hL hC iC
  have key : ∀ k : ℕ, ∫ y : G n, ((chi ((k : ℝ) + 1) y.val : ℝ) : ℂ) * ⟪f y.val, Rd X f' y.val⟫_ℂ ∂μ =
      -(∫ y : G n, ((chi ((k : ℝ) + 1) y.val : ℝ) : ℂ) * ⟪Rd X f y.val, f' y.val⟫_ℂ ∂μ) -
        ∫ y : G n, ((fderiv ℝ (chi ((k : ℝ) + 1)) y.val (y.val * X) : ℝ) : ℂ) * ⟪f y.val, f' y.val⟫_ℂ ∂μ :=
    fun k => weight_ibp hR hL μ f' f (chi ((k : ℝ) + 1)) hf'.1 hf.1 (chi_smooth hL _) (chi_cpt (by positivity)) X
  have tA' := (tB.neg.sub tC).congr fun k => (key k).symm
  have e := tendsto_nhds_unique tA tA'
  rw [e, sub_zero, neg_neg]
end GlobalTheory.CompanionTheory.FcCalc.Ibp
