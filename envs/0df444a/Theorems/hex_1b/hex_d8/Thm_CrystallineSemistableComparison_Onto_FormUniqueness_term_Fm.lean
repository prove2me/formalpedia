-- Prove2me | Theorems.hex_1b.hex_d8.Thm_CrystallineSemistableComparison_Onto_FormUniqueness_term_Fm
-- name    : CrystallineSemistableComparison.Onto.FormUniqueness.term_Fm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:00:06.629845+00:00
-- url     : https://prove2.me/theorems/1bd84759-82b5-5970-8de9-9b7eceb155bb
-- title:
--   Form Uniqueness: term Fm
-- statement:
--   The Form Uniqueness construction uses the term Fm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/FormUniq.lean#L52-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/FormUniq.lean#L52-L88

import Definitions.hex_fd.hex_89.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_LiftsNonempty
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_00.hex_21.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_FormUniq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
universe u v
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.FormUniqueness
open CrystallineSemistableComparison.Onto Pb HT CH
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C]
variable (A : C ⥤ CommAlgCat.{0} R)

theorem CrystallineSemistableComparison.Onto.FormUniqueness.term_Fm (ℓ' : Cn (modF A) 0) : ∀ (k : ℕ) (ℓ : Fin k → Cn (modF A) 0) {m : ℕ} (s : ComposableArrows C m)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : Monotone g),
    tv A s (Fm A ℓ' k ℓ) g hg = tv A s ℓ' (fun _ => g (Fin.last k)) monotone_const *
      ∏ j : Fin k, (tv A s (ℓ j) (fun _ => g j.succ) monotone_const - tv A s (ℓ j) (fun _ => g j.castSucc) monotone_const)
  := by sorry
