-- Prove2me | Theorems.hex_2a.hex_52.Thm_CrystallineSemistableComparison_Onto_FormUniqueness_tv_cupC
-- name    : CrystallineSemistableComparison.Onto.FormUniqueness.tv_cupC
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:00:02.411105+00:00
-- url     : https://prove2.me/theorems/2a52571f-da36-5c26-92b1-d07b28189f1f
-- title:
--   Form Uniqueness: tv cup C
-- statement:
--   The Form Uniqueness construction uses the tv cup C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/FormUniq.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/FormUniq.lean#L41-L45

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

theorem CrystallineSemistableComparison.Onto.FormUniqueness.tv_cupC {p p' n m : ℕ} (h : p + p' = n) (s : ComposableArrows C m) (f : Cn (modF A) p) (f' : Cn (modF A) p')
    (k : Fin (n + 1) → Fin (m + 1)) (hk : Monotone k) :
    tv A s ((mulP A).cupC h f f') k hk = tv A s f (k ∘ front h) (hk.comp (front_mono h)) *
      tv A s f' (k ∘ back h) (hk.comp (back_mono h)) := by sorry
