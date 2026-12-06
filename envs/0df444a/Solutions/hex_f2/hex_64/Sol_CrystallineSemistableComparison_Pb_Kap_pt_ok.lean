-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Kap.pt_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:47:30.923631+00:00
-- url     : https://prove2.me/submissions/8fe203d8-38f9-4905-885f-3aa352c4e552

import Mathlib
import Definitions.hex_b4.hex_09.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RhoFirstChernLaw
import Definitions.hex_dd.hex_8f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_CoefficientReductionFirstChernClassTateTwist
import Definitions.hex_40.hex_a6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ValuationChainProofs_RHofTrSurj
import Definitions.hex_10.hex_ff.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RhoActionCup_RHofTrGen
import Theorems.hex_3a.hex_9f.Thm_CrystallineSemistableComparison_Pb_Kap_basePt_snd
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.Pb.Kap
theorem _root_.solution (M : Model l K) (n : ℕ) (B' : CommRingCat.{0}) (y : PtOver M.X M.p (B.κb (okToOC l K) false n) B') :
    (show PtOver M.X M.p (B.κb (okToOC l K) false (n + 1)) B' from (trMor M n).pt.app B' y).1.2 = y.1.2 := by
  exact basePt_snd (B.schFn M.p) _ (B.red_κb (okToOC l K) false n.le_succ) B' y
end CrystallineSemistableComparison.Pb.Kap
