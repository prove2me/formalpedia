-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ContUniv.coi_ind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T04:06:59.178768+00:00
-- url     : https://prove2.me/submissions/9110faf8-9337-4364-96da-21f4ae6e6a3f

import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_3d.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLocallyConstantToZModPow
import Definitions.hex_6b.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulSubEqZeroOfSum
import Theorems.hex_8b.hex_06.Thm_GlobalTheory_CompanionTheory_ContUniv_ind_mul_ind
import Theorems.hex_46.hex_0d.Thm_GlobalTheory_CompanionTheory_ContUniv_ind_orth
import Theorems.hex_48.hex_92.Thm_GlobalTheory_CompanionTheory_ContUniv_sum_ind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContUniv
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.ContUniv
theorem _root_.solution (A : PAlg l) (m : ℕ) : CompleteOrthogonalIdempotents (ind A m) :=
  ⟨⟨ind_mul_ind A m, fun _ _ h => ind_orth A m h⟩, sum_ind A m⟩
end GlobalTheory.CompanionTheory.ContUniv
