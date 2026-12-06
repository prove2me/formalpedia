-- Prove2me | solution 1 for GlobalTheory.T.teichmuller_mu_galois_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:04:49.665432+00:00
-- url     : https://prove2.me/submissions/30234f02-4d2a-41c7-8d01-e2a1b0448477

import Mathlib
import Definitions.hex_4b.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerMuGaloisCompat
import Definitions.hex_6f.hex_4c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PullT
import Definitions.hex_74.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerMuGaloisCompatStatement
import Theorems.hex_3e.hex_81.Thm_GlobalTheory_CompanionTheory_MuGal_mu_gal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.PAlg CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (r : CrystallineSemistableComparison.Res l K) {N : ℕ} (hT : Mid.TeichmullerCongruence r N) (M : Model l K) (σ : Gal(PadicAlgCl l/K)) (hσ : ∀ w, ACris.galCris σ (r.w w) = r.w w) (n j : ℕ) (t : Mid.HM r M n j), B.galHc (B.schFn M.p) (okToOC l K) σ (galOC_okToOC σ) true n j (Mid.mu r M n j hT t) = Mid.mu r M n j hT (galM r M σ hσ n j t) := by
  first | exact @GlobalTheory.CompanionTheory.MuGal.mu_gal | exact GlobalTheory.CompanionTheory.MuGal.mu_gal | (intros; apply GlobalTheory.CompanionTheory.MuGal.mu_gal <;> assumption)
end _root_.GlobalTheory.T
