-- Prove2me | Theorems.hex_0b.hex_00.Thm_Formalism_L2_SG_Pf_formAllC_holds
-- name    : Formalism.L2.SG.Pf.formAllC_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:27:49.213022+00:00
-- url     : https://prove2.me/theorems/0b00beb0-18ba-51a8-bc65-b0fba2a96062
-- title:
--   Pf: form All C holds
-- statement:
--   The Pf construction uses the form All C holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/FormAll.lean#L115-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/FormAll.lean#L115-L200

import Mathlib
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_6b.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RankOneTensors
import Definitions.hex_68.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_FormAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open MeasureTheory Set Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.Vanish
  NumberField
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.Pf.formAllC_holds : FormAllC := by sorry
