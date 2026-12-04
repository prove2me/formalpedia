-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.G3.teich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:07:12.879483+00:00
-- url     : https://prove2.me/submissions/f675a8ab-03a3-484d-a268-892e8f70b41b

import Mathlib
import Definitions.hex_48.hex_e5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_TeichmullerCongruence
import Definitions.hex_98.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_ResiduePadicIntegersToIntegers
import Theorems.hex_e2.hex_86.Thm_CrystallineSemistableComparison_Pb_G3_struct
import Theorems.hex_62.hex_7b.Thm_CrystallineSemistableComparison_Pb_G3_cong
import Theorems.hex_30.hex_2d.Thm_CrystallineSemistableComparison_Pb_G3_close

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.G3
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.Pb.G3
theorem _root_.solution (r : Res l K) [FiniteDimensional ℚ_[l] K] : ∃ N : ℕ, Mid.TeichmullerCongruence r N := by
  obtain ⟨N, hN⟩ := close r
  refine ⟨N, fun n x => ?_⟩
  rw [Mid.phiQ_pow, struct, ← cong n _ _ (hN x)]
  rw [map_pow, map_pow]
  rfl
end CrystallineSemistableComparison.Pb.G3
