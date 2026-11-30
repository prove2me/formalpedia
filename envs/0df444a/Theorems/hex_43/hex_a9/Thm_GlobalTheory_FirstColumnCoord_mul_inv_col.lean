-- Prove2me | Theorems.hex_43.hex_a9.Thm_GlobalTheory_FirstColumnCoord_mul_inv_col
-- name    : GlobalTheory.FirstColumnCoord.mul_inv_col
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:36:47.949517+00:00
-- url     : https://prove2.me/theorems/43a9e140-2660-5299-82e3-fc3d13f11b76
-- title:
--   First Column Coord: mul inv col
-- statement:
--   The First Column Coord construction uses the mul inv col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCoordinatesInverseFirstColumnInfiniteGL.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCoordinatesInverseFirstColumnInfiniteGL.lean#L44-L48

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
import Definitions.hex_a3.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingCons
import Definitions.hex_b2.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralPiProdTwo
import Definitions.hex_a6.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoordinatesInverseFirstColumnInfiniteGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.OrbitTerm
noncomputable section
open GlobalTheory GlobalTheory.FirstColumnCoord
variable {k : ℕ}

theorem GlobalTheory.FirstColumnCoord.mul_inv_col (A M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (hd : M.det ≠ 0)
    (hM : ∀ a, M a 0 = if a = 0 then 1 else 0) (a) : (A * M⁻¹) a 0 = A a 0 := by sorry
