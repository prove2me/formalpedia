-- Prove2me | Theorems.hex_05.hex_14.Thm_P2M_Formalism_L2_SG_NormCut_normExpSatC__of_acts_5466801ec18c
-- name    : P2M_Formalism_L2_SG_NormCut_normExpSatC__of_acts_5466801ec18c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:01:11.658783+00:00
-- url     : https://prove2.me/theorems/0514bc05-47f5-57b3-ad34-1f4357f7e770
-- title:
--   P2 M Formalism L2 SG Norm Cut norm Exp Sat C  of acts 5466801ec18c: P2 M Formalism L2 SG Norm Cut norm Exp Sat C  of acts 5466801ec18c
-- statement:
--   The P2 M Formalism L2 SG Norm Cut norm Exp Sat C  of acts 5466801ec18c construction uses the P2 M Formalism L2 SG Norm Cut norm Exp Sat C  of acts 5466801ec18c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SatGramCPf.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SatGramCPf.lean#L26-L28

import Mathlib
import Definitions.hex_95.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormClosed
import Definitions.hex_50.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActLStmt
import Definitions.hex_5e.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActR
import Definitions.hex_44.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviOntoSEnd
import Definitions.hex_ff.hex_63.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramCPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NormCut

theorem P2M_Formalism_L2_SG_NormCut_normExpSatC__of_acts_5466801ec18c (hN : NeatC) (hM : MassAC) (hL : Formalism.L2.SG.Pf.SatGramActL.LeftActC')
    (hR : Formalism.L2.SG.Pf.SatGramActR.RightActC') : NormExpSatC' := by sorry

alias «Formalism».«L2».«SG».«NormCut».«normExpSatC'_of_acts» := P2M_Formalism_L2_SG_NormCut_normExpSatC__of_acts_5466801ec18c
