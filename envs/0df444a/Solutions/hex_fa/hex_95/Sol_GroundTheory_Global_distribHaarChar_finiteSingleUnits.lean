-- Prove2me | solution 1 for GroundTheory.Global.distribHaarChar_finiteSingleUnits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:17:25.414266+00:00
-- url     : https://prove2.me/submissions/09b1561a-82f0-48f0-9bd5-e5352e4dc003

import Mathlib
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_cb.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_FiniteAdeleScaling
import Theorems.hex_0c.hex_34.Thm_GroundTheory_Global_coe_finiteSingleUnits
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_23.hex_19.Thm_GroundTheory_Global_distribHaarChar_eq_one_of_forall
import Theorems.hex_dc.hex_3d.Thm_GroundTheory_Global_distribHaarChar_finiteSingleUnits_uniformizer
import Theorems.hex_aa.hex_a6.Thm_GroundTheory_Global_isIntegralUnitAt_finiteSingleUnits_integerUnits
import Theorems.hex_1b.hex_d6.Thm_GroundTheory_Global_nnnorm_integerUnitsToUnits
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_32.hex_b8.Thm_GroundTheory_Global_normalizedAbv_apply
import Theorems.hex_16.hex_d0.Thm_GroundTheory_Global_normalizedAbv_of_irreducible
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk


attribute [local simp] GroundTheory.Global.coe_finiteSingleUnits
attribute [local simp] GroundTheory.Global.finiteAdeleEval_apply

set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain MeasureTheory Measure
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K))
    (z : (v.adicCompletion K)ˣ) :
    distribHaarChar 𝔸ᶠ[K] (finiteSingleUnits v z) = ‖(z : v.adicCompletion K)‖₊ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K)
  have hϖ0 : (ϖ : v.adicCompletion K) ≠ 0 := fun h ↦ hϖ.ne_zero (Subtype.ext h)
  have hϖn : ‖(ϖ : v.adicCompletion K)‖₊ = ((Ideal.absNorm v.asIdeal : ℝ≥0))⁻¹ := by
    refine NNReal.eq ?_
    rw [coe_nnnorm, ← normalizedAbv_apply, normalizedAbv_of_irreducible v hϖ]
    push_cast
    rfl

  have hint : ∀ z : (v.adicCompletion K)ˣ, (z : v.adicCompletion K) ∈ v.adicCompletionIntegers K →
      distribHaarChar 𝔸ᶠ[K] (finiteSingleUnits v z) = ‖(z : v.adicCompletion K)‖₊ := by
    intro z hz
    have hz0 : (⟨z, hz⟩ : v.adicCompletionIntegers K) ≠ 0 := fun h ↦
      z.ne_zero (congrArg Subtype.val h)
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hz0 hϖ
    have hzu : z = integerUnitsToUnits v u * Units.mk0 _ hϖ0 ^ n := by
      refine Units.ext ?_
      have := congrArg Subtype.val hu
      simpa [integerUnitsToUnits] using this
    rw [hzu, map_mul, map_mul, map_pow, map_pow,
      distribHaarChar_eq_one_of_forall (isIntegralUnitAt_finiteSingleUnits_integerUnits v u),
      distribHaarChar_finiteSingleUnits_uniformizer hϖ hϖ0, Units.val_mul, nnnorm_mul,
      nnnorm_integerUnitsToUnits, Units.val_pow_eq_pow_val, nnnorm_pow, Units.val_mk0, hϖn]
  rcases (v.adicCompletionIntegers K).mem_or_inv_mem (z : v.adicCompletion K) with hz | hz
  · exact hint z hz
  · have := hint z⁻¹ (by rwa [Units.val_inv_eq_inv_val])
    rw [map_inv, map_inv, Units.val_inv_eq_inv_val, nnnorm_inv, inv_inj] at this
    exact this
end GroundTheory.Global
