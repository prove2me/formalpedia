-- Prove2me | solution 2 for CrystallineSemistableComparison.glueL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:42:27.01557+00:00
-- url     : https://prove2.me/submissions/3a65c67f-cb68-4524-92f8-73fbadf02a54

import Mathlib
import Definitions.hex_5b.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinBaseChangeP
import Definitions.hex_bd.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_ActSmul
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ec.hex_c1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_FirstChernClassUnique
import Theorems.hex_f3.hex_f9.Thm_P2M_CrystallineSemistableComparison_GlueL__ch_f29c8bfbc51b
import Theorems.hex_be.hex_17.Thm_P2M_CrystallineSemistableComparison_GlueL__refine_2af351340435
import Theorems.hex_34.hex_57.Thm_P2M_CrystallineSemistableComparison_GlueL__act_smul_8161745cbac4
import Theorems.hex_b9.hex_bd.Thm_P2M_CrystallineSemistableComparison_GlueL__phi_smul_f89ab0cf91fb
import Theorems.hex_92.hex_11.Thm_P2M_CrystallineSemistableComparison_GlueL__one_uniq_ff75df8aeb18
import Theorems.hex_74.hex_f9.Thm_P2M_CrystallineSemistableComparison_GlueL__cup_uniq_0853e82a8287
import Theorems.hex_7a.hex_cd.Thm_P2M_CrystallineSemistableComparison_GlueL__cup_smul_b84a3419945c
import Theorems.hex_3a.hex_6b.Thm_P2M_CrystallineSemistableComparison_GlueL__first_chern_class_unique_e83006a584fd
import Theorems.hex_41.hex_a1.Thm_P2M_CrystallineSemistableComparison_GlueL__cup_ex_18760caccdef
import Theorems.hex_44.hex_d0.Thm_CrystallineSemistableComparison_GlueLim_act_smul
import Theorems.hex_56.hex_30.Thm_CrystallineSemistableComparison_GlueLim_cup_ex
import Theorems.hex_60.hex_09.Thm_CrystallineSemistableComparison_GlueLim_cup_smul
import Theorems.hex_e8.hex_5d.Thm_CrystallineSemistableComparison_GlueLim_cup_uniq
import Theorems.hex_52.hex_26.Thm_CrystallineSemistableComparison_GlueLim_one_uniq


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
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open GroundTheory.PAdicHodge
open CrystallineSemistableComparison
namespace CrystallineSemistableComparison
theorem _root_.solution : GlueL := fun _ _ _ Amp hC hR hU hEt hS =>
  { ch := GlueL'.ch Amp hS
    refine := fun M N u hu _ _ a b => GlueL'.refine Amp M N u hu a b
    act_smul := GlueL'.act_smul Amp
    phi_smul := GlueL'.phi_smul Amp
    one_uniq := GlueL'.one_uniq Amp
    cup_uniq := GlueL'.cup_uniq Amp
    cup_smul := GlueL'.cup_smul Amp
    first_chern_class_unique := GlueL'.first_chern_class_unique Amp hR hU hEt
    cup_ex := GlueL'.cup_ex Amp hC }
end CrystallineSemistableComparison
