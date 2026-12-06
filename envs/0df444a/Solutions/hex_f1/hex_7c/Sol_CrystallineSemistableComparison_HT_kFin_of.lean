-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.kFin_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:30:53.105546+00:00
-- url     : https://prove2.me/submissions/0647ed8b-baef-4110-86db-e9766fb63d63

import Mathlib
import Definitions.hex_30.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_KProps
import Definitions.hex_d1.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ResMIncl
import Definitions.hex_d3.hex_ef.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_SplitField
import Definitions.hex_fc.hex_2e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_gr_aff
import Definitions.hex_52.hex_68.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_TfBaseField
import Theorems.hex_38.hex_52.Thm_CrystallineSemistableComparison_HT_tfBase_field
import Theorems.hex_b1.hex_ff.Thm_CrystallineSemistableComparison_HT_hdg_res
import Theorems.hex_cd.hex_d8.Thm_CrystallineSemistableComparison_Pb_cov_ex
import Theorems.hex_d5.hex_e8.Thm_CrystallineSemistableComparison_Pb_glob_van_st
import Theorems.hex_e5.hex_6b.Thm_CrystallineSemistableComparison_Pb_gr_aff_pf
import Theorems.hex_1a.hex_f0.Thm_GlobalTheory_CompanionTheory_GrForm_gr_aff
import Theorems.hex_de.hex_a1.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_inter
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
universe w v u
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb CH CrystallineSemistableComparison.Auxff
namespace CrystallineSemistableComparison.HT
theorem _root_.solution (hF : FinO) : KFin := by
  intro K _ _ X q _ _ a n
  obtain ⟨U⟩ := (cov_ex q).1 inferInstance
  have hU : sSup (Set.range U.U) = ⊤ := U.cover
  have hb := hdg_res q (a + 1) _ hU a (Nat.lt_succ_self a) n
  refine ⟨?_, fun hn => ?_⟩
  · have := hF 1 (a + 1) (tfBase_field K (by omega)) q U _ hU (a : ℤ) ((a : ℤ) + 1) (by omega) (by push_cast; omega) n
    exact Module.Finite.equiv (LinearEquiv.ofBijective _ hb).symm
  · have := (glob_van_st (γ := dividedPowersBot K) (p := 0) (q := q) (κ := Ideal.Quotient.mk ⊥) (grT (smFun X q) a) (TF 1 (a + 1))
      U.U a).1 (fun S hS j hj => gr_aff_pf q _ (U.inter S hS) (a + 1) a j (Nat.lt_succ_self a) hj.ne) n hn
    have h2 : Subsingleton (HQ (TO q 1 (a + 1) (Set.range U.U)) (a : ℤ) ((a : ℤ) + 1) n) := this
    exact hb.1.subsingleton
end CrystallineSemistableComparison.HT
