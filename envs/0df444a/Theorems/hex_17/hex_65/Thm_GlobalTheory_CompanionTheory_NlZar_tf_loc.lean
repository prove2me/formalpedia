-- Prove2me | Theorems.hex_17.hex_65.Thm_GlobalTheory_CompanionTheory_NlZar_tf_loc
-- name    : GlobalTheory.CompanionTheory.NlZar.tf_loc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:01:54.566258+00:00
-- url     : https://prove2.me/theorems/176580e7-ab58-5ca4-866b-fdda2fce11ba
-- title:
--   Nl Zar: tf loc
-- statement:
--   The Nl Zar construction uses the tf loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechRefinementCohomologyBijective.lean#L177-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechRefinementCohomologyBijective.lean#L177-L201

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_9e.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_ZariskiCocycleRefinement
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineSiteZariskiCoveredByAtlas
import Definitions.hex_4e.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenOfThickeningMorphism
import Definitions.hex_51.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechRefinementCohomologyBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NlZar
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {p : ℕ} {X : Scheme.{0}}
    {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}

theorem GlobalTheory.CompanionTheory.NlZar.tf_loc {B : Type} [CommRing B] (a : B) (J : Ideal B) (l : ℕ) (hJ : ∀ x : B, (l : B) * x ∈ J → x ∈ J)
    (x : Localization.Away a) (hx : (l : Localization.Away a) * x ∈ J.map (algebraMap B (Localization.Away a))) :
    x ∈ J.map (algebraMap B (Localization.Away a)) := by sorry
