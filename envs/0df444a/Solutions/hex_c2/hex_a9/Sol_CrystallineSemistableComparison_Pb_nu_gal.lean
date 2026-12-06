-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.nu_gal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:17:46.566865+00:00
-- url     : https://prove2.me/submissions/ecc09054-e9f5-43a8-a44b-25940fbcbca4

import Mathlib
import Definitions.hex_6f.hex_4c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PullT
import Definitions.hex_81.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittComparisonReductionCompatStatement
import Definitions.hex_6d.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittComparisonFrobeniusCompatStatement
import Definitions.hex_8f.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittComparisonGaloisFixedStatement
import Definitions.hex_e3.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittComparisonPullbackCompatStatement
import Definitions.hex_30.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerNuReductionCompatStatement
import Definitions.hex_4c.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerNuFrobeniusCompatStatement
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerNuGaloisCompatStatement
import Definitions.hex_3f.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerNuPullbackCompatStatement
import Definitions.hex_91.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerMuReductionCompatStatement
import Definitions.hex_74.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerMuGaloisCompatStatement
import Definitions.hex_a6.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittAcrisFlatStatement
import Definitions.hex_a5.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisIsAdicCompleteStatement
import Definitions.hex_ac.hex_ce.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_NuPull
import Theorems.hex_c3.hex_b6.Thm_GlobalTheory_T_teichmuller_nu_galois_compat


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
set_option maxHeartbeats 1000000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.PAlg
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution (r : Res l K) {N : ℕ} (hT : Mid.TeichmullerCongruence r N) (M : Model l K) (σ : Gal(PadicAlgCl l/K))
    (hσ : ∀ w, ACris.galCris σ (r.w w) = r.w w) (n j : ℕ) (x : B.Hc (B.schFn M.p) (okToOC l K) true n j) :
    Mid.nu r M n j hT (B.galHc (B.schFn M.p) (okToOC l K) σ (galOC_okToOC σ) true n j x) =
      galM r M σ hσ n j (Mid.nu r M n j hT x) := by apply GlobalTheory.T.teichmuller_nu_galois_compat
end CrystallineSemistableComparison.Pb
