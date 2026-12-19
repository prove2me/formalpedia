-- Prove2me | Theorems.hex_21.hex_78.Thm_GlobalTheory_KZ_AutoPin_norm_eval_le
-- name    : GlobalTheory.KZ.AutoPin.norm_eval_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T16:51:42.681346+00:00
-- url     : https://prove2.me/theorems/2178ff38-21f2-5809-a4e9-7e119ab42d00
-- title:
--   Auto Pin: norm eval le
-- statement:
--   The Auto Pin construction uses the norm eval le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowerSeriesEqOfCongruentValuesAtPrimitiveRoots.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowerSeriesEqOfCongruentValuesAtPrimitiveRoots.lean#L35-L43

import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_b7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefficientCongruenceOfTwistedValues
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SeriesEqZeroOfValsTendstoZero
import Definitions.hex_be.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CoefSup
import Definitions.hex_83.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralIffNormLeOne
import Definitions.hex_b3.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesEqOfCongruentValuesAtPrimitiveRoots
import Theorems.hex_e2.hex_fe.Thm_Formalism_ELL_FormalGroupPointsParam_norm_eval_le
import Theorems.hex_04.hex_39.Thm_Formalism_LT_TorsProof_norm_eval_le
import Theorems.hex_24.hex_9a.Thm_Formalism_MainNotions_LatticeVariant_Pack_eval
import Theorems.hex_f2.hex_2e.Thm_GlobalTheory_HasTriangularWeightPoly_norm_eval_le
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.Ord2 UpperTheory.V.HV Formalism.ConjugateSelfDual PowerSeries
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.AutoPin

theorem GlobalTheory.KZ.AutoPin.norm_eval_le {l : ℕ} [Fact l.Prime] (p : Polynomial (Qbar l)) (N : ℕ) (x : Qbar l) (hx : ‖x‖ ≤ 1)
    (hp : ∀ n, ‖p.coeff n‖ ≤ 1) (h0 : ∀ n < N, p.coeff n = 0) : ‖p.eval x‖ ≤ ‖x‖ ^ N := by sorry
