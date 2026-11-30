-- Prove2me | solution 1 for GroundTheory.Global.QuasiCharacter.exists_norm_eq_rpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:33:23.986937+00:00
-- url     : https://prove2.me/submissions/da516483-ba72-43a7-9dfd-83a8cf3cdc30

import Mathlib
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_f5.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureNormOne
import Definitions.hex_fb.hex_06.Def_GroundTheory_GlobalFields_WeilGroups_QuasiCharacter
import Theorems.hex_f1.hex_cf.Thm_GroundTheory_Global_QuasiCharacter_modulePow_zero
import Theorems.hex_06.hex_b7.Thm_GroundTheory_Global_QuasiCharacter_norm_apply_pos
import Theorems.hex_95.hex_60.Thm_GroundTheory_Global_QuasiCharacter_norm_eq_one_of_mem_normOneSubgroup
import Theorems.hex_c5.hex_f3.Thm_GroundTheory_Global_HeckeCharacter_toIdele_diagonal
import Theorems.hex_1b.hex_8d.Thm_GroundTheory_Global_IdeleClassGroup_continuous_mk
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_4c.hex_17.Thm_GroundTheory_Global_IdeleGroup_coe_finiteComponent
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_68.hex_95.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_2c.hex_27.Thm_GroundTheory_Global_IdeleGroup_toFinite_ofFinite
import Theorems.hex_be.hex_54.Thm_GroundTheory_Global_IdeleGroup_toInfinite_ofFinite
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.HeckeCharacter.toIdele_diagonal
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteComponent
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteComponent_finiteUnitsSingle
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.toFinite_ofFinite
attribute [local simp] GroundTheory.Global.IdeleGroup.toInfinite_ofFinite
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk


attribute [local simp] GroundTheory.Global.QuasiCharacter.modulePow_zero

set_option autoImplicit false
open Topology NumberField
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Global
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
open GroundTheory.Global.QuasiCharacter
variable {K}
variable (ψ : QuasiCharacter K)
namespace GroundTheory.Global.QuasiCharacter
theorem _root_.solution :
    ∃ σ : ℝ, ∀ c, ‖((ψ c : ℂˣ) : ℂ)‖ = (IdeleClassGroup.ideleModule K c : ℝ) ^ σ := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
  let sec : {r : ℝ // 0 < r} →* IdeleClassGroup K := (IdeleClassGroup.mk K).comp (moduleSection w)
  have hsec : ∀ t, IdeleClassGroup.ideleModule K (sec t) = t := fun t ↦ by
    simp [sec, IdeleClassGroup.ideleModule_mk]
  have hcont : Continuous fun x : ℝ ↦ ‖((ψ (sec (expPos x)) : ℂˣ) : ℂ)‖ :=
    continuous_norm.comp (Units.continuous_val.comp (ψ.continuous.comp
      ((IdeleClassGroup.continuous_mk K).comp ((continuous_moduleSection w).comp
        expPosHomeomorph.continuous))))
  let f : ℝ →+ ℝ :=
    { toFun := fun x ↦ Real.log ‖((ψ (sec (expPos x)) : ℂˣ) : ℂ)‖
      map_zero' := by
        have h0 : expPos 0 = 1 := Subtype.ext Real.exp_zero
        simp [h0]
      map_add' := fun x y ↦ by
        simp only [expPos_add, map_mul, Units.val_mul, norm_mul]
        exact Real.log_mul (ψ.norm_apply_pos _).ne' (ψ.norm_apply_pos _).ne' }
  have hf : Continuous f := hcont.log fun x ↦ (ψ.norm_apply_pos _).ne'
  refine ⟨f 1, fun c ↦ ?_⟩
  set t := IdeleClassGroup.ideleModule K c with ht
  have hd : c * (sec t)⁻¹ ∈ IdeleClassGroup.normOneSubgroup K := by
    rw [IdeleClassGroup.normOneSubgroup, MonoidHom.mem_ker, map_mul, map_inv, hsec, ← ht,
      mul_inv_cancel]
  have hc : c = c * (sec t)⁻¹ * sec t := by rw [inv_mul_cancel_right]
  have ht' : t = expPos (Real.log t) := Subtype.ext (Real.exp_log t.2).symm
  have hlin : f (Real.log t) = Real.log t * f 1 := by
    simpa using map_real_smul f hf (Real.log t) 1
  have hval : ‖((ψ (sec t) : ℂˣ) : ℂ)‖ = Real.exp (f (Real.log t)) := by
    change _ = Real.exp (Real.log ‖((ψ (sec (expPos (Real.log t))) : ℂˣ) : ℂ)‖)
    rw [Real.exp_log (ψ.norm_apply_pos _), ← ht']
  rw [hc, map_mul, Units.val_mul, norm_mul, ψ.norm_eq_one_of_mem_normOneSubgroup hd, one_mul, hval,
    hlin, Real.rpow_def_of_pos t.2]
end GroundTheory.Global.QuasiCharacter
