-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AcrMod.fil_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:28:34.862556+00:00
-- url     : https://prove2.me/submissions/24ab7e69-2599-4d8f-b811-3ddbcb8a2d28

import Mathlib
import Definitions.hex_5d.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtendedDividedPowers
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_68.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversal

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AcrMod
variable {l : ℕ} [Fact l.Prime] (A : PAlg l) (n : ℕ)
namespace GlobalTheory.CompanionTheory.AcrMod
theorem _root_.solution (r : ℕ) : A.Fil n r = ((base l).Fil n r).map (mapAcr A.fromBase n) := by
  refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.2 (mapAcr_fil A.fromBase n r))
  rw [PAlg.Fil, Ideal.span_le]
  rintro _ ⟨k, hk, rfl⟩
  rw [← mapAcr_dxi A.fromBase n k]
  exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨k, hk, rfl⟩)
end GlobalTheory.CompanionTheory.AcrMod
