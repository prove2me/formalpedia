-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Kap.homGal_good_of_galRed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:28:34.475713+00:00
-- url     : https://prove2.me/submissions/8a2a47ea-2ae8-40c5-aea4-59a8a4906e50

import Mathlib
import Definitions.hex_9c.hex_09.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_GaloisCupProducts_HomGalGoodRHof
import Definitions.hex_2e.hex_5c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_GaloisCupProducts_NmHONmPullBBMap
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
import Definitions.hex_75.hex_50.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_GaloisCupProducts_HomGalGood
import Theorems.hex_08.hex_cc.Thm_CrystallineSemistableComparison_Pb_Kap_nmHO_nmGB_bMap
import Theorems.hex_1f.hex_67.Thm_CrystallineSemistableComparison_Pb_nmHM_redM
import Theorems.hex_79.hex_2a.Thm_CrystallineSemistableComparison_Pb_nm_muB
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_CompanionTheory_RedPull_nmHM_redM
import Theorems.hex_e3.hex_3c.Thm_P2M_CrystallineSemistableComparison_Pb_Kap_pullR_id__d2398ceb0060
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
variable {m : ℕ} {L : Lev (per l K) m} (hL : L.Good) (g : K.fixingSubgroup) (M : Model l K)
variable (s : ℕ) (hQ : ∀ T, QB L M s T → QA L M s (((nmB M hL).mor 0).obj T))
  (rH : ∀ n j, M.Hc false n j →ₛₗ[L.lam] HM (QA L M s) none ((l : L.A) ^ n) j)
namespace CrystallineSemistableComparison.Pb.Kap
theorem _root_.solution (hr : GalRed hL g M s rH) : (homGal hL g M s hQ rH).Good where
  ℓ := rfl
  lam c := hL.σ_lam g c
  ι a := (hL.σ_ι g a).symm
  o k := hL.σB_K g k
  tS n j x := ((M.galH false j (IntermediateField.fixingSubgroupEquiv K g)).comm n x).symm
  r n j x := hr n j x
  red n j z := nmHM_redM _ l s none n j z
  b j z := nmHO_nmGB_bMap hL g M s hQ j z
  μ j v := (nm_muB (nmGB hL g M) (Category.id_comp _) 1 s (hL.σB_K g) j v).trans (congrArg _ (pullR_id' M.q j v))
end CrystallineSemistableComparison.Pb.Kap
