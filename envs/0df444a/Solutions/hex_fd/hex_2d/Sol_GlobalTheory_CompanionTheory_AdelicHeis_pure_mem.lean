-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AdelicHeis.pure_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:29:24.353825+00:00
-- url     : https://prove2.me/submissions/6ec5743b-4324-496e-bc6b-d7c531446795

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Theorems.hex_30.hex_8d.Thm_GlobalTheory_CompanionTheory_AdelicHeis_temperate_char
import Theorems.hex_dc.hex_cf.Thm_GlobalTheory_CompanionTheory_AdelicHeis_mul_mem_SB
import Theorems.hex_99.hex_74.Thm_GlobalTheory_CompanionTheory_AdelicHeis_isLocallyConstant_fin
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
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_36.hex_dc.Thm_GroundTheory_Global_continuous_finiteAdeleInr
import Theorems.hex_a1.hex_c6.Thm_GroundTheory_Global_continuous_infiniteAdeleInl
import Theorems.hex_61.hex_69.Thm_GroundTheory_Global_continuous_mixedToInfinite
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk



set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct Topology Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicHeis
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.AdelicHeis
theorem _root_.solution {κ : Type} [Fintype κ] (ψ : AddChar (AdeleRing (𝓞 F) F) ℂ) (hψ : Continuous ψ) (hn : ∀ x, ‖ψ x‖ = 1)
    (x₁ y : κ → AdeleRing (𝓞 F) F) (f : SchwartzMap (κ → mixedEmbedding.mixedSpace F) ℂ)
    (g : (κ → FiniteAdeleRing (𝓞 F) F) → ℂ) (hg : g ∈ SB (κ → FiniteAdeleRing (𝓞 F) F)) :
    (fun x => ψ (x ⬝ᵥ y) * pureA F f g (x + x₁)) ∈ schA F κ := by
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace F
  let a : (κ → mixedEmbedding.mixedSpace F) →+ AdeleRing (𝓞 F) F :=
    { toFun := fun u => (fun i => GroundTheory.Global.infiniteAdeleInl (GroundTheory.Global.mixedToInfinite F (u i))) ⬝ᵥ y
      map_zero' := by simp
      map_add' := fun u v => by simp [dotProduct, add_mul, Finset.sum_add_distrib] }
  have ha : Continuous a := by
    refine continuous_finsetSum _ fun i _ => Continuous.mul ?_ continuous_const
    exact GroundTheory.Global.continuous_infiniteAdeleInl.comp
      (GroundTheory.Global.continuous_mixedToInfinite.comp (continuous_apply i))
  have hT : Function.HasTemperateGrowth fun u => ψ (a u) :=
    temperate_char _ (hψ.comp ha) (fun _ => hn _) (by simp) fun s t => by rw [map_add, AddChar.map_add_eq_mul]
  let ψf : AddChar (FiniteAdeleRing (𝓞 F) F) ℂ := ψ.compAddMonoidHom GroundTheory.Global.finiteAdeleInr
  have hf : IsLocallyConstant ψf :=
    isLocallyConstant_fin ψf (hψ.comp GroundTheory.Global.continuous_finiteAdeleInr) fun _ => hn _
  refine Submodule.subset_span ⟨SchwartzMap.smulLeftCLM ℂ (fun u => ψ (a u))
    (SchwartzMap.compSubConstCLM ℂ (-fun i => e (x₁ i).1) f),
    fun x => ψf (x ⬝ᵥ fun i => (y i).2) * g (x + fun i => (x₁ i).2), mul_mem_SB hf _ _ hg, ?_⟩
  funext x
  have k1 : x ⬝ᵥ y = a (fun i => e (x i).1) + GroundTheory.Global.finiteAdeleInr ((fun i => (x i).2) ⬝ᵥ fun i => (y i).2) := by
    show _ = (∑ i, _) + _
    simp only [dotProduct, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : GroundTheory.Global.mixedToInfinite F (e (x i).1) = (x i).1 := e.symm_apply_apply _
    rw [this]
    refine Prod.ext (α := InfiniteAdeleRing F) (β := FiniteAdeleRing (𝓞 F) F) ?_ ?_
    · simp [GroundTheory.Global.adeleRing_add_fst, GroundTheory.Global.infiniteAdeleInl_fst, GroundTheory.Global.finiteAdeleInr_fst]
    · simp [GroundTheory.Global.adeleRing_add_snd, GroundTheory.Global.infiniteAdeleInl_snd, GroundTheory.Global.finiteAdeleInr_snd]
  have k2 : (fun i => e ((x + x₁) i).1) = (fun i => e (x i).1) + fun i => e (x₁ i).1 :=
    funext fun i => map_add e (x i).1 (x₁ i).1
  have k3 : (fun i => ((x + x₁) i).2) = (fun i => (x i).2) + fun i => (x₁ i).2 := rfl
  unfold pureA
  rw [SchwartzMap.smulLeftCLM_apply_apply hT, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add, k1,
    AddChar.map_add_eq_mul, k2, k3, smul_eq_mul]
  simp only [ψf, AddChar.compAddMonoidHom_apply, e]
  ring
end GlobalTheory.CompanionTheory.AdelicHeis
