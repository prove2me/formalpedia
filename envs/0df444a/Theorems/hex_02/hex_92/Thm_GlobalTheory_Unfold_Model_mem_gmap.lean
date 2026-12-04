-- Prove2me | Theorems.hex_02.hex_92.Thm_GlobalTheory_Unfold_Model_mem_gmap
-- name    : GlobalTheory.Unfold.Model.mem_gmap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T18:11:56.506311+00:00
-- url     : https://prove2.me/theorems/02928346-5479-50ef-996a-8097f5cb30dd
-- title:
--   Model: mem gmap
-- statement:
--   The Model construction uses the mem gmap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/UnitriangularLatticeStabiliserSubFrameAutomorphi.lean#L78-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/UnitriangularLatticeStabiliserSubFrameAutomorphi.lean#L78-L82

import Mathlib
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_41.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UnitriangularLatticeStabiliserSubFrameAutomorphi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {T T' : D.host.E} (F : LFlag (VS D) D.R.rS T) (F' : LFlag (VS D) D.R.rS T')

theorem GlobalTheory.Unfold.Model.mem_gmap (h : GV D) (Λ : LV D) (x) : x ∈ Formalism.HermitianLatticesTheory.gmap h Λ ↔ h.symm x ∈ Λ := by sorry
