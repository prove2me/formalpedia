-- Prove2me | Theorems.hex_38.hex_50.Thm_Formalism_L2_SG_Pf_AtPt_goal_of
-- name    : Formalism.L2.SG.Pf.AtPt.goal_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:24:10.398509+00:00
-- url     : https://prove2.me/theorems/385017f5-4010-507b-8e1c-532c3e626e32
-- title:
--   At Pt: goal of
-- statement:
--   The At Pt construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L363-L366
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L363-L366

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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {R : Type*} [CommRing R] {n : ℕ}

theorem Formalism.L2.SG.Pf.AtPt.goal_of {L U M Z : Matrix (Fin n) (Fin n) R} (hL : IsLo L) (hU : IsUp U) (h : Z = L * M * U) :
    ∃ uL uU : Matrix (Fin n) (Fin n) R, (∀ a, uL a a = 1 ∧ uU a a = 1) ∧
      (∀ a b, a < b → uL a b = 0 ∧ uU b a = 0) ∧ Z = uL * M * uU := by sorry
