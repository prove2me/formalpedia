-- Prove2me | Theorems.hex_0d.hex_42.Thm_GlobalTheory_Eis_Conv_Bdd_prod
-- name    : GlobalTheory.Eis.Conv.Bdd.prod
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:14:12.127184+00:00
-- url     : https://prove2.me/theorems/0d424c57-15cd-5299-8a8a-4ef059ef84f3
-- title:
--   Bdd: prod
-- statement:
--   The Bdd construction uses the prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L128-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L128-L129

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_28.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemEntries
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv
open Matrix Formalism.UG GlobalTheory.Doubling
open scoped NNReal
variable {Q X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem GlobalTheory.Eis.Conv.Bdd.prod {f : Q → X} {g : Q → Y} (h : Bdd f) (h' : Bdd g) : Bdd fun q => (f q, g q) := by sorry
