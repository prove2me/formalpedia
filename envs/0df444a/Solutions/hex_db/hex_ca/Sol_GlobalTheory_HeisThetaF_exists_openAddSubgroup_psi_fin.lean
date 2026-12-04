-- Prove2me | solution 1 for GlobalTheory.HeisThetaF.exists_openAddSubgroup_psi_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:29:31.812766+00:00
-- url     : https://prove2.me/submissions/18e0e4c5-81e1-462b-9e1a-32ff7fe456f1

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_e1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionHeisenbergInvariant
import Theorems.hex_f6.hex_74.Thm_GlobalTheory_HeisThetaF_nonarch_Af
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_23.hex_80.Thm_GroundTheory_Global_eq_one_of_forall_norm_pow_two_pow_sub_one_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.HeisThetaF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.HeisThetaF
theorem _root_.solution (ψ : AddChar (AF F) ℂ) (hψ : Continuous ψ) :
    ∃ K : OpenAddSubgroup (Af F), ∀ y ∈ K, ψ (pairA F 0 y) = 1 := by
  haveI := nonarch_Af F
  have hι : Continuous fun y : Af F => pairA F 0 y := continuous_const.prodMk continuous_id
  have hW : {y : Af F | ‖ψ (pairA F 0 y) - 1‖ < 1 / 2} ∈ nhds (0 : Af F) := by
    refine (isOpen_lt ((hψ.comp hι).sub continuous_const).norm continuous_const).mem_nhds ?_
    show ‖ψ (pairA F 0 0) - 1‖ < 1 / 2
    have : pairA F 0 0 = 0 := rfl
    rw [this, AddChar.map_zero_eq_one, sub_self, norm_zero]
    norm_num
  obtain ⟨K, hK⟩ := NonarchimedeanAddGroup.is_nonarchimedean _ hW
  refine ⟨K, fun y hy => GroundTheory.Global.eq_one_of_forall_norm_pow_two_pow_sub_one_lt fun k => ?_⟩
  have h1 : ψ (pairA F 0 y) ^ (2 ^ k) = ψ (pairA F 0 ((2 ^ k : ℕ) • y)) := by
    rw [← AddChar.map_nsmul_eq_pow]
    congr 1
    show (2 ^ k : ℕ) • ((0 : Ainf F), y) = ((0 : Ainf F), (2 ^ k : ℕ) • y)
    rw [Prod.smul_mk, smul_zero]
  rw [h1]
  exact hK (K.toAddSubgroup.nsmul_mem hy _)
end GlobalTheory.HeisThetaF
