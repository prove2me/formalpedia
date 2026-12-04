-- Prove2me | Theorems.hex_17.hex_1e.Thm_GlobalTheory_LFun_CellBound_tExp_lo
-- name    : GlobalTheory.LFun.CellBound.tExp_lo
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:11:55.640976+00:00
-- url     : https://prove2.me/theorems/171e9d6b-eb80-54b5-8936-724ac7ec1007
-- title:
--   Cell Bound: t Exp lo
-- statement:
--   The Cell Bound construction uses the t Exp lo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryIwasawaCellBoundSmallTorusDoubleCoset.lean#L102-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryIwasawaCellBoundSmallTorusDoubleCoset.lean#L102-L108

import Mathlib
import Definitions.hex_63.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeVecMemFixed
import Definitions.hex_5e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiJFrame
import Definitions.hex_c9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryIwasawaCellBoundSmallTorusDoubleCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.InertThetaCompare
open GlobalTheory GlobalTheory.LFun GlobalTheory.LFun.CellBound

theorem GlobalTheory.LFun.CellBound.tExp_lo {n : ℕ} (a : Fin (n / 2) → ℤ) (i : Fin (n / 2)) :
    tExp n (n / 2) a ⟨i.1, by omega⟩ = a i := by sorry
