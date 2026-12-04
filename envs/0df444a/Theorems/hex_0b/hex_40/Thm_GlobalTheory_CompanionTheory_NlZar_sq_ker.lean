-- Prove2me | Theorems.hex_0b.hex_40.Thm_GlobalTheory_CompanionTheory_NlZar_sq_ker
-- name    : GlobalTheory.CompanionTheory.NlZar.sq_ker
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:01:59.64771+00:00
-- url     : https://prove2.me/theorems/0b40eeef-f7e6-5f7e-8def-a9e3aea85664
-- title:
--   Nl Zar: sq ker
-- statement:
--   The Nl Zar construction uses the sq ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechRefinementCohomologyBijective.lean#L98-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechRefinementCohomologyBijective.lean#L98-L109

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
universe w v u
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C]
variable {A : C ⥤ CommAlgCat.{0} R}

theorem GlobalTheory.CompanionTheory.NlZar.sq_ker (a b : IdF A) {T' L : C} (l : T' ⟶ L) (d : A.obj T')
    (h : ∀ x, (A.map l).hom x ∈ b.S L → ∃ n : ℕ, d ^ n * x ∈ b.S T')
    (x : (sq a b).obj T') (hx : ((sq a b).map l).hom x = 0) :
    ∃ n : ℕ, (sqAct a b).ρ T' (d ^ n) x = 0 := by sorry
