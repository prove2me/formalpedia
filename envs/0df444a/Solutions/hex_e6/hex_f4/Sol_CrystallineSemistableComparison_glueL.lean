-- Prove2me | solution 1 for CrystallineSemistableComparison.glueL
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:37:29.796317+00:00
-- url     : https://prove2.me/submissions/59e4228d-ceee-4715-b9c2-cbb54f7961ad

import Mathlib
import Definitions.hex_5b.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinBaseChangeP
import Definitions.hex_bd.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_ActSmul
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ec.hex_c1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_FirstChernClassUnique
import Theorems.hex_60.hex_09.Thm_CrystallineSemistableComparison_GlueLim_cup_smul
import Theorems.hex_34.hex_57.Thm_P2M_CrystallineSemistableComparison_GlueL__act_smul_8161745cbac4
import Theorems.hex_6f.hex_bb.Thm_P2M_CrystallineSemistableComparison_GlueL__bil_534ea588b01d
import Theorems.hex_f3.hex_f9.Thm_P2M_CrystallineSemistableComparison_GlueL__ch_f29c8bfbc51b
import Theorems.hex_41.hex_a1.Thm_P2M_CrystallineSemistableComparison_GlueL__cup_ex_18760caccdef
import Theorems.hex_74.hex_f9.Thm_P2M_CrystallineSemistableComparison_GlueL__cup_uniq_0853e82a8287
import Theorems.hex_3a.hex_6b.Thm_P2M_CrystallineSemistableComparison_GlueL__first_chern_class_unique_e83006a584fd
import Theorems.hex_92.hex_11.Thm_P2M_CrystallineSemistableComparison_GlueL__one_uniq_ff75df8aeb18
import Theorems.hex_b9.hex_bd.Thm_P2M_CrystallineSemistableComparison_GlueL__phi_smul_f89ab0cf91fb
import Theorems.hex_be.hex_17.Thm_P2M_CrystallineSemistableComparison_GlueL__refine_2af351340435
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison
namespace GlueL'
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (Amp : ∀ M : Model l K, E.LineData M.X → Prop)
theorem cup_smul {M : Model l K} (a : (dat Amp).Ch M) {i j : ℕ} (c c' : (per l K).A) (x : ((dat Amp).A a).N i)
    (y : ((dat Amp).A a).N j) (z : ((dat Amp).A a).N (i + j)) :
    ((dat Amp).A a).cup x y z → ((dat Amp).A a).cup (c • x) (c' • y) ((c * c') • z) :=
  GlueLim.cup_smul M.MS _ _ (fun n _ _ x y => (CH.mulP (AcrEl M.P n)).cup rfl x y) (bil M) c c' x y z
end GlueL'
end CrystallineSemistableComparison
end
end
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
theorem solution : GlueL := by
  exact fun _ _ _ Amp hC hR hU hEt hS =>
  { ch := GlueL'.ch Amp hS
    refine := fun M N u hu _ _ a b => GlueL'.refine Amp M N u hu a b
    act_smul := GlueL'.act_smul Amp
    phi_smul := GlueL'.phi_smul Amp
    one_uniq := GlueL'.one_uniq Amp
    cup_uniq := GlueL'.cup_uniq Amp
    cup_smul := GlueL'.cup_smul Amp
    first_chern_class_unique := GlueL'.first_chern_class_unique Amp hR hU hEt
    cup_ex := GlueL'.cup_ex Amp hC }
