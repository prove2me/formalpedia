-- Prove2me | Theorems.hex_08.hex_8f.Thm_Formalism_L2_SG_TermOp_Vanish_rcm_mv_rat
-- name    : Formalism.L2.SG.TermOp.Vanish.rcm_mv_rat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T14:35:01.474288+00:00
-- url     : https://prove2.me/theorems/088f671e-8c7e-5c48-b10a-7464bf2fd1c8
-- title:
--   Vanish: rcm mv rat
-- statement:
--   The Vanish construction uses the rcm mv rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RCocompactPfMain.lean#L46-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RCocompactPfMain.lean#L46-L54

import Mathlib
import Definitions.hex_ff.hex_5b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPf
import Definitions.hex_cf.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfConj
import Definitions.hex_22.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfMain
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
open Formalism.L2.SG.Full
variable {D : D7} (X : HidaSetting D)

theorem Formalism.L2.SG.TermOp.Vanish.rcm_mv_rat {x : X.B.I.Ginf} {M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E}
    (hx : ∀ v, uMat (x v) = (X.B.I.P v)⁻¹ * M.map (X.B.I.φ v) * X.B.I.P v) (v : InfinitePlace X.B.I.F) :
    Mv X v x = (Gr X M).map (X.B.I.φ v) := by sorry
