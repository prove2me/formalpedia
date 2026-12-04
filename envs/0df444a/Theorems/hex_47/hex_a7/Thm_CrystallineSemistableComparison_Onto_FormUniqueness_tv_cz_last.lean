-- Prove2me | Theorems.hex_47.hex_a7.Thm_CrystallineSemistableComparison_Onto_FormUniqueness_tv_cz_last
-- name    : CrystallineSemistableComparison.Onto.FormUniqueness.tv_cz_last
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:00:10.452073+00:00
-- url     : https://prove2.me/theorems/47a79f33-abf1-5543-89d9-a0268d1fb949
-- title:
--   Form Uniqueness: tv cz last
-- statement:
--   The Form Uniqueness construction uses the tv cz last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/FormUniq.lean#L147-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/FormUniq.lean#L147-L152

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
variable {K : Type} [Field K] {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of K)) (V : Z.Opens)
variable {q V}

theorem CrystallineSemistableComparison.Onto.FormUniqueness.tv_cz_last {m : ℕ} (v : ∀ T : (inU q V).FullSubcategory, T.obj.B) (s : ComposableArrows (inU q V).FullSubcategory m) :
    (tv (AF q V) s (cz v) (fun _ => Fin.last m) monotone_const : (s.obj (Fin.last m)).obj.B) = v (s.obj (Fin.last m)) := by sorry
