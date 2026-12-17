-- Prove2me | solution 1 for GlobalTheory.LogModel.cov_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:19:22.671675+00:00
-- url     : https://prove2.me/submissions/7afbacd7-6187-4b4c-961f-3d771708d156

import Mathlib
import Definitions.hex_45.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogBallBd
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_f4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalInverseQuantitativeBallStatement
import Definitions.hex_06.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNegLogBallBoundStatement
import Definitions.hex_a9.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogBallBoundLocalChart
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
open AlgebraicGeometry MeasureTheory GlobalTheory.ChernReg GlobalTheory.ShFam GlobalTheory.CxPts Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.LogModel
open Metric
namespace GlobalTheory.LogModel
theorem _root_.solution {d : ℕ} (s : Set (ReciprocityTheory.L2DbarEstimates.V d)) (Ψ : ReciprocityTheory.L2DbarEstimates.V d → ReciprocityTheory.L2DbarEstimates.V d) (J : ℝ)
    (g : ReciprocityTheory.L2DbarEstimates.V d → ENNReal) (hs : MeasurableSet s) (hinj : Set.InjOn Ψ s)
    (hd : ∀ x ∈ s, HasFDerivWithinAt Ψ (fderiv ℝ Ψ x) s x) (hJ : 0 < J)
    (hdet : ∀ x ∈ s, J ≤ |(fderiv ℝ Ψ x).det|) :
    ∫⁻ x in s, g (Ψ x) ≤ ENNReal.ofReal J⁻¹ * ∫⁻ y in Ψ '' s, g y := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hd hinj]
  calc ∫⁻ x in s, g (Ψ x) = ∫⁻ x in s, ENNReal.ofReal J⁻¹ * (ENNReal.ofReal J * g (Ψ x)) := by
        refine lintegral_congr fun x => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hJ.ne', ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal J⁻¹ * ∫⁻ x in s, ENNReal.ofReal J * g (Ψ x) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
        refine mul_le_mul' le_rfl (setLIntegral_mono' hs fun x hx => ?_)
        gcongr
        exact hdet x hx
end GlobalTheory.LogModel
