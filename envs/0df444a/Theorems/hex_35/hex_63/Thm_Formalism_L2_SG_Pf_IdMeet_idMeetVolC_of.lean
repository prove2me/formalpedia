-- Prove2me | Theorems.hex_35.hex_63.Thm_Formalism_L2_SG_Pf_IdMeet_idMeetVolC_of
-- name    : Formalism.L2.SG.Pf.IdMeet.idMeetVolC_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:57:57.316289+00:00
-- url     : https://prove2.me/theorems/3563db8c-90f6-521f-8415-96230e77f2c8
-- title:
--   Id Meet: id Meet Vol C of
-- statement:
--   The Id Meet construction uses the id Meet Vol C of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IdMeetVolPf.lean#L29-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IdMeetVolPf.lean#L29-L38

import Definitions.hex_77.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdMeetKey
import Definitions.hex_aa.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdMeetVolPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdMeet
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.IdBlocks Formalism.L2.SG.Full
  Formalism.L2.SG.PoincareInHH.Cut

theorem Formalism.L2.SG.Pf.IdMeet.idMeetVolC_of (hK : IdMeetKeyC) (hV : VolColC) : IdMeetVolC := by sorry
