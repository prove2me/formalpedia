-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.half1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T08:44:21.319242+00:00
-- url     : https://prove2.me/submissions/343f2649-24db-4d53-9184-d8416a7d3e1f

import Mathlib
import Definitions.hex_e5.hex_cd.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ExistsIsLiftOfEtP
import Definitions.hex_0b.hex_88.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_H1LiftNaturality
import Definitions.hex_d4.hex_c3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernRestrictionCocycle
import Definitions.hex_ee.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_Half1
import Theorems.hex_2a.hex_4d.Thm_CrystallineSemistableComparison_HT_exists_isLift_of_etP
import Theorems.hex_cc.hex_22.Thm_CrystallineSemistableComparison_HT_h1_lift_add
import Theorems.hex_58.hex_c5.Thm_CrystallineSemistableComparison_HT_h1_lift_galois
import Theorems.hex_7e.hex_8c.Thm_CrystallineSemistableComparison_HT_h1_lift_naturality
import Theorems.hex_77.hex_ec.Thm_CrystallineSemistableComparison_HT_h1_lift_of_firstChern
import Theorems.hex_5c.hex_a1.Thm_CrystallineSemistableComparison_HT_h1_lift_shift
import Theorems.hex_15.hex_f0.Thm_CrystallineSemistableComparison_HT_h1_lift_smul
import Theorems.hex_d2.hex_cb.Thm_CrystallineSemistableComparison_HT_isLift_cupS_of_cupT
import Theorems.hex_50.hex_a0.Thm_CrystallineSemistableComparison_HT_isLift_oneS_of_lev_eq_one
import Theorems.hex_69.hex_3a.Thm_CrystallineSemistableComparison_HT_shS_eq_of_isLift
import Theorems.hex_c6.hex_75.Thm_GlobalTheory_CompanionTheory_ContUniv_Tends_add
import Theorems.hex_03.hex_4f.Thm_GlobalTheory_CompanionTheory_LogAlgPf_DP_add
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_09.hex_45.Thm_GroundTheory_PAdicHodge_IsAdicSum_add
import Theorems.hex_4b.hex_8e.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_add
import Theorems.hex_ba.hex_fc.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_smul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.HT
theorem _root_.solution (ht : TFil l) {e : E.EtFam l K} (he : EtP e) : Half1 ht (fun {_} r {_} v x => IsLift ht e r v x) where
  comp h := h.1
  ex := exists_isLift_of_etP ht he
  uniq := shS_eq_of_isLift ht
  add := h1_lift_add ht he
  smul := h1_lift_smul ht he
  sh := h1_lift_shift ht he
  gal := h1_lift_galois ht he
  nat := h1_lift_naturality ht he
  cup := isLift_cupS_of_cupT ht he
  one := isLift_oneS_of_lev_eq_one ht he
  first_chern_class_exists := he.first_chern_class_exists
  c1 := h1_lift_of_firstChern ht he
end CrystallineSemistableComparison.HT
