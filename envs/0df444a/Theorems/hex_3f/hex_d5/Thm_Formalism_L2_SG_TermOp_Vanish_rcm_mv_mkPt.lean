-- Prove2me | Theorems.hex_3f.hex_d5.Thm_Formalism_L2_SG_TermOp_Vanish_rcm_mv_mkPt
-- name    : Formalism.L2.SG.TermOp.Vanish.rcm_mv_mkPt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T14:45:24.117091+00:00
-- url     : https://prove2.me/theorems/3fd527b3-a7c0-50b4-a19a-865f0395ba40
-- title:
--   Vanish: rcm mv mk Pt
-- statement:
--   The Vanish construction uses the rcm mv mk Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RCocompactPfMain.lean#L80-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RCocompactPfMain.lean#L80-L85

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

theorem Formalism.L2.SG.TermOp.Vanish.rcm_mv_mkPt (C : ∀ v : InfinitePlace X.B.I.F, Matrix (Kap X) (Kap X) ℂ)
    (hC : ∀ v, (C v)ᴴ * JBv X v * C v = JBv X v) (v : InfinitePlace X.B.I.F) : Mv X v (rcm_mkPt X C hC) = C v := by sorry
