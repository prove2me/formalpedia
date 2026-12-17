-- Prove2me | Theorems.hex_1d.hex_5d.Thm_GlobalTheory_FlagFibre_abs_det_fderiv_flag
-- name    : GlobalTheory.FlagFibre.abs_det_fderiv_flag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:24:23.359647+00:00
-- url     : https://prove2.me/theorems/1d5d8c9f-5038-5e09-b5e7-eca907e416a1
-- title:
--   Flag Fibre: abs det fderiv flag
-- statement:
--   The Flag Fibre construction uses the abs det fderiv flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaJacobianDeterminant.lean#L94-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaJacobianDeterminant.lean#L94-L166

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
import Definitions.hex_3c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobiDensityWeightedThetaIntegralZero
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_dc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeWeightedRootProductSum
import Definitions.hex_f6.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetTriangularConjugateEqDiagonalRatio
import Definitions.hex_24.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaJacobianDeterminant
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_30.hex_46.Thm_GlobalTheory_FlagChain_IsCov_id
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory Matrix
open GlobalTheory GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (emb jacDens)
open GlobalTheory.FlagFibre (Low uni)
open GlobalTheory.FlagFormDeg (apolar)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open scoped ContDiff ComplexOrder Classical
open GlobalTheory GlobalTheory.FlagFibre

theorem GlobalTheory.FlagFibre.abs_det_fderiv_flag (m : ℕ) (g : Matrix (Fin m) (Fin m) ℂ) (φ : (Low m → ℂ) → Low m → ℂ)
    (B : (Low m → ℂ) → Matrix (Fin m) (Fin m) ℂ) (x : Low m → ℂ)
    (hB : ∀ᶠ y in 𝓝 x, (B y).BlockTriangular id ∧ g * uni y = uni (φ y) * B y)
    (hdet : IsUnit (B x).det) (hφ : DifferentiableAt ℂ φ x)
    (hBd : ∀ a c, DifferentiableAt ℂ (fun y => B y a c) x) :
    |((fderiv ℂ φ x).restrictScalars ℝ).det| = ∏ s : Low m, ‖B x s.1.1 s.1.1 / B x s.1.2 s.1.2‖ ^ 2 := by sorry
