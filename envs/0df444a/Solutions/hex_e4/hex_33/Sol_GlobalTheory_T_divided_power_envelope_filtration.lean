-- Prove2me | solution 1 for GlobalTheory.T.divided_power_envelope_filtration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:11:54.735232+00:00
-- url     : https://prove2.me/submissions/380ad056-d775-421f-97e5-276c9b7c8f2b

import Mathlib
import Definitions.hex_41.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerEnvelopeFiltration
import Mathlib
import Definitions.hex_a1.hex_9f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_AdmissibleMap
import Definitions.hex_2f.hex_6f.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsDividedPowersAug
import Definitions.hex_ee.hex_ed.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_FilIsSubDPIdeal
import Definitions.hex_6e.hex_12.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_RingTrunc
import Definitions.hex_c2.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerPolynomialFiltrationStatement
import Definitions.hex_3a.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleLiftingOfNilIdealStatement
import Definitions.hex_1b.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerEnvelopeFiltrationStatement
import Theorems.hex_22.hex_95.Thm_GlobalTheory_CompanionTheory_PDCrit_coeff_criteria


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {B : Type} [CommRing B] {J : Ideal B} (δ : DividedPowers J) (b : ℕ →₀ B) (r : ℕ) (c : B), ((b.sum fun k c => algebraMap B (pq B).P c * (eta δ).dpow k ((pq B).e 1)) ∈ fil (eta δ) r ↔ ∀ k, b k ∈ fil δ (r - k)) ∧ ((b.sum fun k c => algebraMap B (pq B).P c * (eta δ).dpow k ((pq B).e 1)) ∈ fil (eta δ) r ⊔ Ideal.span {algebraMap B (pq B).P c} ↔ ∀ k, b k ∈ fil δ (r - k) ⊔ Ideal.span {c}) ∧ ((b.sum fun k c => algebraMap B (pq B).P c * (eta δ).dpow k ((pq B).e 1)) ∈ Ideal.span {algebraMap B (pq B).P c} ↔ ∀ k, b k ∈ Ideal.span {c}) ∧ ((b.sum fun k c => algebraMap B (pq B).P c * (eta δ).dpow k ((pq B).e 1)) = 0 ↔ ∀ k, b k = 0) := by
  first | exact @GlobalTheory.CompanionTheory.PDCrit.coeff_criteria | exact GlobalTheory.CompanionTheory.PDCrit.coeff_criteria | (intros; apply GlobalTheory.CompanionTheory.PDCrit.coeff_criteria <;> assumption)
end _root_.GlobalTheory.T
