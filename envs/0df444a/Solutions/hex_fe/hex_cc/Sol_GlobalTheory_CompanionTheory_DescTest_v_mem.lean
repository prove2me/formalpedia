-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DescTest.v_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:05:50.765455+00:00
-- url     : https://prove2.me/submissions/c42cd323-d468-4446-9353-54630db5d17c

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_68.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversal
import Definitions.hex_42.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsilonCyclotomicElementProperties
import Definitions.hex_e0.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompShiftZero
import Definitions.hex_3e.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DescOfDes
import Theorems.hex_4b.hex_b3.Thm_GlobalTheory_CompanionTheory_DescTest_fv_mem
import Theorems.hex_83.hex_80.Thm_GlobalTheory_CompanionTheory_DescTest_fil_eq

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
universe w v u t
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DescTest
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] (F : Fn O) (κ : O →+* OC l)
namespace GlobalTheory.CompanionTheory.DescTest
theorem _root_.solution (k : Bool) (n : ℕ) (ρ : ℕ → ℕ) (hk : k = false ∨ ρ = 0) (r : ℕ) (T : (F.pt κ).Elements)
    (y : T.1.Acr n) :
    y ∈ (gObj F κ k n T).pdPow (ρ r) ↔ ∃ x : (FilF l n (ρ r)).obj T.1, fv x = y := by
  rw [fil_eq F κ k n ρ hk T r]
  exact ⟨fun h => ⟨fmk y h, rfl⟩, fun ⟨x, hx⟩ => hx ▸ fv_mem x⟩
end GlobalTheory.CompanionTheory.DescTest
