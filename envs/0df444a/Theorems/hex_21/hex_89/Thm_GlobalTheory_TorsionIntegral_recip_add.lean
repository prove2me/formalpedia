-- Prove2me | Theorems.hex_21.hex_89.Thm_GlobalTheory_TorsionIntegral_recip_add
-- name    : GlobalTheory.TorsionIntegral.recip_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:04:14.604137+00:00
-- url     : https://prove2.me/theorems/21891236-2230-5f7b-9757-a9fc6fcd85db
-- title:
--   Torsion Integral: recip add
-- statement:
--   The Torsion Integral construction uses the recip add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeierstrassPTorsionIntegralAndDistinctMod.lean#L87-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeierstrassPTorsionIntegralAndDistinctMod.lean#L87-L176

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_88.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPTorsionIntegralAndDistinctMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.TorsionIntegral

theorem GlobalTheory.TorsionIntegral.recip_add (L : PeriodPair) {z w s1 s2 s4 : ℂ} (h1 : IsRecip L z s1)
    (hw : w ∉ L.lattice) (h2 : L.weierstrassP w * s2 = 1) (h4 : IsRecip L (z - w) s4)
    (hD : (1 + L.g₂ / 4 * s1 * s2) ^ 2 + L.g₃ * s1 * s2 * (s1 + s2) ≠ 0) :
    IsRecip L (z + w) ((2 * (s1 + s2) - L.g₂ / 2 * s1 * s2 * (s1 + s2) - L.g₃ * s1 ^ 2 * s2 ^ 2) /
      ((1 + L.g₂ / 4 * s1 * s2) ^ 2 + L.g₃ * s1 * s2 * (s1 + s2)) - s4) := by sorry
