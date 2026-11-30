-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaLUniq.wa_neg_dim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:27:38.176227+00:00
-- url     : https://prove2.me/submissions/add31cbf-e4ed-4e3b-8e00-1348e4d29eed

import Mathlib
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_fc.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_WAniso
import Theorems.hex_af.hex_45.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_wa_sig_quad
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
variable {n : Type} [Fintype n] [DecidableEq n]
namespace PI.UnitaryGroupMassFormula.BetaLUniq
theorem _root_.solution {p q m : ℕ} (J : Matrix n n ℂ) (Q : Matrix n (Fin p ⊕ Fin q) ℂ)
    (hQ : Qᴴ * J * Q = Formalism.UG.Jpq p q) (hc : Fintype.card n = p + q) (V : Fin m → n → ℂ)
    (hV : ∀ x : Fin m → ℂ, ∑ k, x k • V k = 0 → x = 0)
    (hneg : ∀ x : Fin m → ℂ, (star (∑ k, x k • V k) ⬝ᵥ (J *ᵥ ∑ k, x k • V k)).re ≤ 0) :
    m ≤ q := by
  let M : Matrix n (Fin p ⊕ Fin m) ℂ :=
    Matrix.of fun i k => Sum.elim (fun a => Q i (Sum.inl a)) (fun b => V b i) k
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    rw [Matrix.mulVecLin_apply] at hx
    let u : Fin p ⊕ Fin q → ℂ := Sum.elim (x ∘ Sum.inl) 0
    have hM : M *ᵥ x = Q *ᵥ u + ∑ k, x (Sum.inr k) • V k := by
      funext i
      simp [M, u, mulVec, dotProduct, Fintype.sum_sum_type, Finset.sum_apply, mul_comm]
    rw [hM] at hx
    have hv : ∑ k, x (Sum.inr k) • V k = -(Q *ᵥ u) := eq_neg_of_add_eq_zero_right hx
    have h1 := wa_sig_quad J Q hQ u
    have hn := hneg (fun k => x (Sum.inr k))
    rw [hv] at hn
    simp only [star_neg, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg] at hn
    rw [h1] at hn
    simp only [u, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Pi.zero_apply, star_zero,
      mul_zero, Finset.sum_const_zero, sub_zero] at hn
    have hre : ∀ z : ℂ, (star z * z).re = Complex.normSq z := by
      intro z; simp [Complex.normSq_apply, Complex.mul_re]
    simp only [Complex.re_sum, hre] at hn
    have hA := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (x (Sum.inl i)))).1
      (le_antisymm hn (Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)))
    have hxl : ∀ a, x (Sum.inl a) = 0 := fun a => Complex.normSq_eq_zero.1 (hA a (Finset.mem_univ _))
    have hu0 : u = 0 := by
      funext k; rcases k with a | b
      · simp [u, hxl a]
      · simp [u]
    rw [hu0, mulVec_zero, neg_zero] at hv
    have hxr := hV (fun k => x (Sum.inr k)) hv
    funext k
    rcases k with a | b
    · exact hxl a
    · exact congrFun hxr b
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simp [Module.finrank_fintype_fun_eq_card] at this
  omega
end PI.UnitaryGroupMassFormula.BetaLUniq
