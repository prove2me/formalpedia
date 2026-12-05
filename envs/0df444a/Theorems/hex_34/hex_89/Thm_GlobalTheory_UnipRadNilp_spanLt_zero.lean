-- Prove2me | Theorems.hex_34.hex_89.Thm_GlobalTheory_UnipRadNilp_spanLt_zero
-- name    : GlobalTheory.UnipRadNilp.spanLt_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:49:38.138867+00:00
-- url     : https://prove2.me/theorems/34892d85-f00a-5377-8a74-1fa6f14d7f3b
-- title:
--   Unip Rad Nilp: span Lt zero
-- statement:
--   The Unip Rad Nilp construction uses the span Lt zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealPlaceFlagUnipotentRadicalIsUnipotent.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealPlaceFlagUnipotentRadicalIsUnipotent.lean#L39-L43

import Mathlib
import Definitions.hex_f5.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NGClosed
import Definitions.hex_6b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPlaceFlagUnipotentRadicalIsUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.UnipRadNilp
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates
variable {n r : ℕ}

theorem GlobalTheory.UnipRadNilp.spanLt_zero (e : Fin r → Fin n → ℂ) : spanLt e 0 = ⊥ := by sorry
