-- Prove2me | solution 2 for GlobalTheory.T.integer_mem_lattice_sub_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T18:23:22.662504+00:00
-- url     : https://prove2.me/submissions/a953d5fe-dc50-4f99-a1fa-b855fdd88761

import Mathlib
import Definitions.hex_9a.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegerMemLatticeSubBound
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_46.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegerMemLatticeSubBoundStatement
import Theorems.hex_04.hex_e8.Thm_GlobalTheory_CompanionTheory_LatOKElem_ok_mem_sub
import Theorems.hex_d3.hex_3d.Thm_GroundTheory_PAdicHodge_IsAdicSum_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K], ∀ x : OK l K, ∃ c : ℕ, ∀ M k : ℕ, 2 * c ≤ M → Lat.pk l k (Lat.kP l K x) ∈ Lat.sub (Lat.fk l k) (xi0 l) l M := by
  first | exact @GlobalTheory.CompanionTheory.LatOKElem.ok_mem_sub | exact GlobalTheory.CompanionTheory.LatOKElem.ok_mem_sub | (intros; apply GlobalTheory.CompanionTheory.LatOKElem.ok_mem_sub <;> assumption)
end _root_.GlobalTheory.T
