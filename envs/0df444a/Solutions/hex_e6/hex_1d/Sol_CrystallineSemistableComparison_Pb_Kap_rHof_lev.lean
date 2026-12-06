-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Kap.rHof_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:53:36.834331+00:00
-- url     : https://prove2.me/submissions/af2a61e6-5e7e-4a24-803d-8cf0979d0ce7

import Mathlib
import Definitions.hex_0d.hex_c9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RestrictionInclusions_RHofIncl
import Definitions.hex_77.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne
import Definitions.hex_58.hex_af.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RestrictionInclusions_PullHcId
import Theorems.hex_96.hex_d1.Thm_CrystallineSemistableComparison_Pb_Kap_RestrictedLevelComparison_pullHc_id
import Theorems.hex_d8.hex_bd.Thm_CrystallineSemistableComparison_Pb_Kap_RestrictedLevelComparison_dOf_lev
import Theorems.hex_0e.hex_dc.Thm_CrystallineSemistableComparison_Pb_red_nm
import Theorems.hex_bb.hex_ee.Thm_GlobalTheory_CompanionTheory_RedNat_red_nm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable (S : LevSys (per l K)) (hS : S.Good) (hC : ∀ m, (S.L m).CrisOK)
namespace CrystallineSemistableComparison.Pb.Kap
theorem _root_.solution (M : Model l K) (m s n j : ℕ) (x : M.Hc false n j) :
    nmHM (nmLevA S hS m M) l s none n j (rHof (dOf S hS hC (m + 1)) (hcOf S hS hC (m + 1)) M s n j x) =
      rHof (dOf S hS hC m) (hcOf S hS hC m) M s n j x := by
  have hcomp := RestrictedLevelComparison.dOf_lev S hS hC m n
  have e : nmHM (nmLevA S hS m M) l s none n j (rHof (dOf S hS hC (m + 1)) (hcOf S hS hC (m + 1)) M s n j x) =
      rHof (dOf S hS hC m) (hcOf S hS hC m) M s n j
        (B.pullHc (okToOC l K) (B.schMap (𝟙 M.X) (Category.id_comp _)) false n j x) :=
    (red_nm (dOf S hS hC (m + 1) n) (dOf S hS hC m n) s (nmLevA S hS m M) _ _ _ _ _ (hcOf S hS hC (m + 1) n)
      (hcOf S hS hC m n) _ _ (fun _ _ => rfl) hcomp none j x).symm
  exact e.trans (congrArg (rHof (dOf S hS hC m) (hcOf S hS hC m) M s n j) (RestrictedLevelComparison.pullHc_id M n j x))
end CrystallineSemistableComparison.Pb.Kap
