-- Prove2me | Theorems.hex_08.hex_3e.Thm_GlobalTheory_CompanionTheory_PDTrunc_pull_bij_of_adj
-- name    : GlobalTheory.CompanionTheory.PDTrunc.pull_bij_of_adj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:59:38.758233+00:00
-- url     : https://prove2.me/theorems/083e18b8-620d-50a7-a095-04073046a87d
-- title:
--   PDTrunc: pull bij of adj
-- statement:
--   The PDTrunc construction uses the pull bij of adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FilteredCohomologyRestrictionBijective.lean#L17-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FilteredCohomologyRestrictionBijective.lean#L17-L52

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ee.hex_ed.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_FilIsSubDPIdeal
import Definitions.hex_64.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FilteredCohomologyRestrictionBijective
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PDTrunc
universe w w' v u v' u'
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']

theorem GlobalTheory.CompanionTheory.PDTrunc.pull_bij_of_adj {F : C ⥤ ModuleCat.{w} R} {F' : C' ⥤ ModuleCat.{w} R} (m : CH.Mor F F' (RingHom.id R))
    (L : C ⥤ C') (a : L ⊣ m.G)
    (hb : ∀ T, Function.Bijective fun x => m.τ (L.obj T) ((F.map (a.unit.app T)).hom x)) (n : ℕ) :
    Function.Bijective (m.pull n) := by sorry
