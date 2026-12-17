-- Prove2me | Theorems.hex_3a.hex_87.Thm_GlobalTheory_UnitInvBilin_rot_rel
-- name    : GlobalTheory.UnitInvBilin.rot_rel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:59:44.296201+00:00
-- url     : https://prove2.me/theorems/3a871994-ee79-5251-ae22-7480cc1e3dbd
-- title:
--   Unit Inv Bilin: rot rel
-- statement:
--   The Unit Inv Bilin construction uses the rot rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantBilinearTraceFormula.lean#L128-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantBilinearTraceFormula.lean#L128-L151

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
import Definitions.hex_3c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobiDensityWeightedThetaIntegralZero
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_dc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeWeightedRootProductSum
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantBilinearTraceFormula
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory GlobalTheory.UnitInvBilin
open Matrix
variable {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] ℂ)

theorem GlobalTheory.UnitInvBilin.rot_rel
    (hU : ∀ U : Matrix (Fin r) (Fin r) ℂ, Uᴴ * U = 1 → ∀ F F', B (Uᴴ * F * U) (Uᴴ * F' * U) = B F F')
    (a c : Fin r) (hac : a ≠ c) (x y : ℝ) (hxy : x ^ 2 + y ^ 2 = 1) :
    let b := fun p q s t : Fin r => B (single p q 1) (single s t 1)
    b a a a a = (x : ℂ) ^ 4 * b a a a a +
        (x : ℂ) ^ 2 * (y : ℂ) ^ 2 * (b a a c c + b c c a a + b a c c a + b c a a c) + (y : ℂ) ^ 4 * b c c c c ∧
    b c c c c = (y : ℂ) ^ 4 * b a a a a +
        (x : ℂ) ^ 2 * (y : ℂ) ^ 2 * (b a a c c + b c c a a + b a c c a + b c a a c) + (x : ℂ) ^ 4 * b c c c c ∧
    b a a c c = (x : ℂ) ^ 2 * (y : ℂ) ^ 2 * b a a a a + (x : ℂ) ^ 4 * b a a c c + (y : ℂ) ^ 4 * b c c a a -
        (x : ℂ) ^ 2 * (y : ℂ) ^ 2 * (b a c c a + b c a a c) + (x : ℂ) ^ 2 * (y : ℂ) ^ 2 * b c c c c := by sorry
