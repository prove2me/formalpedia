-- Prove2me | Theorems.hex_38.hex_59.Thm_GlobalTheory_IndefiniteRowSideFullHecke_KappaLatticeEvaluation_Pinned_of_laws
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.KappaLatticeEvaluation.Pinned.of_laws
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:07:03.671564+00:00
-- url     : https://prove2.me/theorems/3859cfe0-cf70-534a-b54a-31dad82962af
-- title:
--   Pinned: of laws
-- statement:
--   The Pinned construction uses the of laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/KappaLatticeEvaluation.lean#L65-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/KappaLatticeEvaluation.lean#L65-L65

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_6c.hex_b2.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_KaSmallNonpos
import Definitions.hex_62.hex_f4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_KappaLatticeEvaluation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.KappaLatticeEvaluation
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
variable {D : D7}

theorem GlobalTheory.IndefiniteRowSideFullHecke.KappaLatticeEvaluation.Pinned.of_laws {T : Core D} (h : LawsM T) : Pinned T := by sorry
