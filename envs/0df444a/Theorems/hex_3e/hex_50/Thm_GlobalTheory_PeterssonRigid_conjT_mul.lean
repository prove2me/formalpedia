-- Prove2me | Theorems.hex_3e.hex_50.Thm_GlobalTheory_PeterssonRigid_conjT_mul
-- name    : GlobalTheory.PeterssonRigid.conjT_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:46:04.079047+00:00
-- url     : https://prove2.me/theorems/3e5095be-19dd-411b-af14-983e528a0210
-- title:
--   Petersson Rigid: conj T mul
-- statement:
--   The Petersson Rigid construction uses the conj T mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/UnitFrameRealUnitaryOrbitGramRigid.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/UnitFrameRealUnitaryOrbitGramRigid.lean#L24-L27

import Mathlib
import Definitions.hex_aa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProbabilityMeasureAutQuotientNormalized
import Definitions.hex_6e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsometryApplyEqOfFormSubNeZero
import Definitions.hex_eb.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitFrameRealUnitaryOrbitGramRigid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MeasureTheory Topology Matrix NumberField ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume
open scoped ENNReal
open GlobalTheory GlobalTheory.PeterssonRigid

theorem GlobalTheory.PeterssonRigid.conjT_mul {r : ℕ} (M x y : Matrix (Fin r) (Fin r) ℂ) :
    (x * y)ᵀ * M * (x * y).map (starRingEnd ℂ) = yᵀ * (xᵀ * M * x.map (starRingEnd ℂ)) * y.map (starRingEnd ℂ) := by sorry
