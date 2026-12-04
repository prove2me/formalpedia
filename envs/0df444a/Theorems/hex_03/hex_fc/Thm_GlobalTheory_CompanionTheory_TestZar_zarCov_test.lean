-- Prove2me | Theorems.hex_03.hex_fc.Thm_GlobalTheory_CompanionTheory_TestZar_zarCov_test
-- name    : GlobalTheory.CompanionTheory.TestZar.zarCov_test
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:11:51.505191+00:00
-- url     : https://prove2.me/theorems/03fc1ea8-b729-5ac9-89ed-3467b08d82c6
-- title:
--   Test Zar: zar Cov test
-- statement:
--   The Test Zar construction uses the zar Cov test property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AcrTeichProd.lean#L183-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AcrTeichProd.lean#L183-L202

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineSiteZariskiCoveredByAtlas
import Definitions.hex_7f.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversalStatement
import Definitions.hex_d4.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentLocalizationUniversalStatement
import Definitions.hex_58.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentRefinementOfUnimodularStatement
import Definitions.hex_7d.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrTeichProd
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
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TestZar
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.TestZar.zarCov_test : ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] (F : Fn O) (κ : O →+* OC l) {d : ℕ} (𝒜 : F.Atlas d)
    (k : Bool) (n r : ℕ), ZarCov (gT F κ k n ⋙ (pdS (Lc F κ k n) ((base l).cris n) r).fn)
      fun T => ∃ α, (𝒜.V α).In ((gT F κ k n).obj T).y.1.2 := by sorry
