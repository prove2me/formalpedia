-- Prove2me | Theorems.hex_40.hex_37.Thm_GlobalTheory_CompanionTheory_SiteTrCrit_sum_eq
-- name    : GlobalTheory.CompanionTheory.SiteTrCrit.sum_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:56:22.797663+00:00
-- url     : https://prove2.me/theorems/4037b717-fc08-5098-9979-0cd34cc4c81f
-- title:
--   Site Tr Crit: sum eq
-- statement:
--   The Site Tr Crit construction uses the sum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TruncatedEnvelopeFiltrationQuotient.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TruncatedEnvelopeFiltrationQuotient.lean#L15-L20

import Mathlib
import Definitions.hex_a1.hex_9f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_AdmissibleMap
import Definitions.hex_2f.hex_6f.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsDividedPowersAug
import Definitions.hex_ee.hex_ed.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_FilIsSubDPIdeal
import Definitions.hex_6e.hex_12.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_RingTrunc
import Definitions.hex_c2.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerPolynomialFiltrationStatement
import Definitions.hex_3a.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleLiftingOfNilIdealStatement
import Definitions.hex_30.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedEnvelopeFiltrationQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Site
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiteTrCrit
variable {B : Type} [CommRing B] {J : Ideal B}

theorem GlobalTheory.CompanionTheory.SiteTrCrit.sum_eq (δ : DividedPowers J) (b : ℕ →₀ B) :
    (b.sum fun k c => algebraMap B (pq B).P c * (eta δ).dpow k ((pq B).e 1)) =
      Finsupp.linearCombination B (pq B).e b := by sorry
