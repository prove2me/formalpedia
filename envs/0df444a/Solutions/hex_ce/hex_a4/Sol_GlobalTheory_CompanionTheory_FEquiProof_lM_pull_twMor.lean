-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FEquiProof.lM_pull_twMor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T20:46:30.318182+00:00
-- url     : https://prove2.me/submissions/edeb9c47-74b1-4b72-94ad-dfae3da23184

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_6a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullPullOfPullC
import Theorems.hex_91.hex_55.Thm_GlobalTheory_CompanionTheory_FEquiProof_pull_pull_of_pullC
import Theorems.hex_db.hex_e4.Thm_GlobalTheory_CompanionTheory_FEquiProof_lM_pullC_twMor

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
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FEquiProof
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace GlobalTheory.CompanionTheory.FEquiProof
theorem _root_.solution (hT : TwUg) (hN : LcNat) (H : RIn l) (r : Roots l) (M : Model l K) (σ : Gal(PadicAlgCl l/K)) (n j : ℕ)
    (x : CH.H (pM H r M n).L j) :
    (lM hN H r M n).pull j ((twMor hT H r M σ n).pull j x) = (gaM M σ n).pull j ((lM hN H r M n).pull j x) :=
  pull_pull_of_pullC (twMor hT H r M σ n) (lM hN H r M n) (lM hN H r M n) (gaM M σ n) j
    (lM_pullC_twMor hT hN H r M σ n j) x
end GlobalTheory.CompanionTheory.FEquiProof
