-- Prove2me | Theorems.hex_01.hex_8b.Thm_Formalism_L2_SG_Pf_AtPt_pTau_map
-- name    : Formalism.L2.SG.Pf.AtPt.pTau_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:47:21.010765+00:00
-- url     : https://prove2.me/theorems/018bd9db-f1d1-56cb-81f1-9923f1e3ba22
-- title:
--   At Pt: p Tau map
-- statement:
--   The At Pt construction uses the p Tau map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L90-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L90-L101

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AtPt
open Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups

theorem Formalism.L2.SG.Pf.AtPt.pTau_map {A B : Type} [Zero A] [Zero B] (f : ℕ → ℕ → A → B) (bs : List (A × ℕ)) (a i : ℕ)
    (h : i < (bs.map Prod.snd).sum) :
    pTau (mapBlocks f a bs) i = f (a + pSt bs i) (pSz bs i) (pTau bs i) := by sorry
