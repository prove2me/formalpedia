-- Prove2me | Theorems.hex_1e.hex_b8.Thm_Formalism_L2_SG_TermOp_Vanish_map_proj
-- name    : Formalism.L2.SG.TermOp.Vanish.map_proj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T13:01:12.033547+00:00
-- url     : https://prove2.me/theorems/1eb895be-2c31-5086-899a-aa5e9265eaea
-- title:
--   Vanish: map proj
-- statement:
--   The Vanish construction uses the map proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RCocompactPfApprox.lean#L110-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RCocompactPfApprox.lean#L110-L117

import Definitions.hex_ff.hex_5b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPf
import Definitions.hex_58.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfKer
import Definitions.hex_cf.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfConj
import Definitions.hex_f7.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatPf
import Definitions.hex_0f.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfApprox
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
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.UnipB Formalism.L2.SG.Pf.Unip
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.Vanish

theorem Formalism.L2.SG.TermOp.Vanish.map_proj {D : D7} (X : HidaSetting D) (v : InfinitePlace X.B.I.F) [Invertible (2 : X.B.I.E)]
    [Invertible (2 : ℂ)] (J J' A : Matrix (Kap X) (Kap X) X.B.I.E) :
    (proj J J' A).map (X.B.I.φ v) = proj (J.map (X.B.I.φ v)) (J'.map (X.B.I.φ v)) (A.map (X.B.I.φ v)) := by sorry
