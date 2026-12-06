-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Kap.RestrictedLevelComparison.dOf_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:47:41.516896+00:00
-- url     : https://prove2.me/submissions/c0463c03-0c4f-45c0-a655-1cf378bf8cc6

import Mathlib
import Definitions.hex_0d.hex_c9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RestrictionInclusions_RHofIncl
import Definitions.hex_77.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne
import Definitions.hex_58.hex_af.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RestrictionInclusions_PullHcId
import Theorems.hex_8b.hex_ab.Thm_CrystallineSemistableComparison_PAlg_isBase_base
import Theorems.hex_25.hex_db.Thm_CrystallineSemistableComparison_RL_base_acr
import Theorems.hex_ea.hex_fd.Thm_GlobalTheory_CompanionTheory_TensOne_isBase_base
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open CrystallineSemistableComparison.Pb.Kap.RestrictedLevelComparison
namespace CrystallineSemistableComparison.Pb.Kap.RestrictedLevelComparison
theorem _root_.solution (m n : ℕ) (y : (PAlg.base l).Acr n) :
    (dOf S hS hC m n).ρ y = lnMap (S.dA m) l le_rfl ((dOf S hS hC (m + 1) n).ρ y) := by
  obtain ⟨c, rfl⟩ := ((RL.base_acr (PAlg.base l) PAlg.isBase_base).2 n).1 y
  rw [hcOf, hcOf, ← hS.dlam m c]
  exact Ideal.quotientMap_mk.symm
end CrystallineSemistableComparison.Pb.Kap.RestrictedLevelComparison
