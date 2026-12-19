-- Prove2me | solution 1 for CrystallineSemistableComparison.crystallineComparison.PinP.pin_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:30:29.720045+00:00
-- url     : https://prove2.me/submissions/2a14ce70-a26c-4b5d-812d-2bac53bc1a3c

import Definitions.hex_a0.hex_4a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_TeichmullerRootsUnity_RootsUnityPullback_TeichDvd
import Definitions.hex_dd.hex_f6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_TeichmullerRootsUnity_RootsUnityPullback_IsMuMmG
import Definitions.hex_f7.hex_c9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PhiAIter
import Definitions.hex_24.hex_38.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_MuNu
import Definitions.hex_45.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_MapFrobW
import Definitions.hex_05.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_NormLLtOne
import Definitions.hex_df.hex_9e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_TeichmullerRootsUnity_PinFixed
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.crystallineComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.crystallineComparison
namespace PinP
theorem _root_.solution (r : Res l K) {N : ℕ} (hT : Pb.Mid.TeichmullerCongruence r N) (F : Pb.Fac r N) (hF : Pb.Pinned r hT F)
    (M : Model l K) (hM : M.Sm) (j : ℕ) (y : Pb.LW r M j) (n : ℕ) :
    levH (F.β M j ((1 : Pb.AW r) ⊗ₜ y)) n = Pb.Mid.mu r M n j hT (Pb.bW r M n j (y.1 n)) := by
  refine (congrArg (fun w => levH w n) ((hF M hM j).2 ((1 : Pb.AW r) ⊗ₜ y))).trans ?_
  change Pb.Mid.mu r M n j hT ((1 : Pb.AW r) • Pb.bW r M n j (y.1 n)) = _
  exact congrArg (Pb.Mid.mu r M n j hT) (one_smul _ _)
end PinP
end CrystallineSemistableComparison.crystallineComparison
