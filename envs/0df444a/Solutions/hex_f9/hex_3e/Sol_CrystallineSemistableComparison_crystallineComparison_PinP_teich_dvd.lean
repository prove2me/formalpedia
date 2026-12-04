-- Prove2me | solution 1 for CrystallineSemistableComparison.crystallineComparison.PinP.teich_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:13:56.303479+00:00
-- url     : https://prove2.me/submissions/36efe94b-8cb1-4600-9a5e-f67bad55eff5

import Definitions.hex_98.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_ResiduePadicIntegersToIntegers
import Definitions.hex_a0.hex_4a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_TeichmullerRootsUnity_RootsUnityPullback_TeichDvd
import Theorems.hex_0a.hex_a2.Thm_CrystallineSemistableComparison_crystallineComparison_PinP_close_dvd
import Theorems.hex_62.hex_7b.Thm_CrystallineSemistableComparison_Pb_G3_cong
import Theorems.hex_e2.hex_86.Thm_CrystallineSemistableComparison_Pb_G3_struct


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
open CrystallineSemistableComparison CrystallineSemistableComparison.crystallineComparison CrystallineSemistableComparison.crystallineComparison.PinP
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.crystallineComparison.PinP
theorem _root_.solution (r : Res l K) [FiniteDimensional ℚ_[l] K] (f : ℕ) (hf : 0 < f) :
    ∃ N : ℕ, f ∣ N ∧ Pb.Mid.TeichmullerCongruence r N := by
  obtain ⟨N, hfN, hN⟩ := close_dvd r f hf
  refine ⟨N, hfN, fun n x => ?_⟩
  rw [Pb.Mid.phiQ_pow, Pb.G3.struct, ← Pb.G3.cong n _ _ (hN x)]
  rw [map_pow, map_pow]
  rfl
end CrystallineSemistableComparison.crystallineComparison.PinP
