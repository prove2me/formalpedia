-- Prove2me | solution 1 for Formalism.L2.KerInert.SharpPolyP.sp_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:57:28.525015+00:00
-- url     : https://prove2.me/submissions/977985a1-3395-4331-8a8c-ff344ac6b098

import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_a6.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SharpPoly
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open MvPolynomial Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SharpPolyP
open Formalism.L2.Ker Formalism.L2.DIV Formalism.BasicNotions Formalism.L2.KerInert.SharpPolyP.Det
variable {ι : Type} [Fintype ι] {a : ℕ}
namespace Formalism.L2.KerInert.SharpPolyP
theorem _root_.solution (w : ι → Fin a → ℕ) (P : Pol ℂ ι a)
    (hw : ∀ x β, IsBor β → eval (pt (fun τ => x τ * β τ)) P = (∏ τ, ∏ r, β τ r r ^ w τ r) * eval (pt x) P)
    (τ0 : ι) (hpos : ∀ r, 1 ≤ w τ0 r) (x : ι → Matrix (Fin a) (Fin a) ℂ) (hx : (x τ0).det = 0) :
    eval (pt x) P = 0 := by
  classical
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hx
  have hS : (Finset.univ.filter fun i => v i ≠ 0).Nonempty := by
    by_contra hne
    apply hv0
    funext i
    by_contra hi
    exact hne ⟨i, by simpa using hi⟩
  obtain ⟨k, hvk, hgt⟩ : ∃ k, v k ≠ 0 ∧ ∀ i, k < i → v i = 0 := by
    refine ⟨(Finset.univ.filter fun i => v i ≠ 0).max' hS, ?_, ?_⟩
    · have := Finset.max'_mem _ hS
      simpa using this
    · intro i hi
      by_contra h
      have : i ≤ (Finset.univ.filter fun i => v i ≠ 0).max' hS := Finset.le_max' _ i (by simp [h])
      exact absurd hi (not_lt.2 this)
  let bt : ℂ → ι → Matrix (Fin a) (Fin a) ℂ := fun t τ => Matrix.of fun r s =>
    if τ = τ0 then (if s = k then (if r = k then t else if r < k then t * v r / v k else 0) else if r = s then 1 else 0)
    else if r = s then 1 else 0
  have hbor : ∀ t, t ≠ 0 → IsBor (bt t) := by
    intro t ht τ
    constructor
    · intro r s hsr
      simp only [bt, Matrix.of_apply]
      split_ifs with h1 h2 h3 h4 h5 h6 <;>
        first
        | rfl
        | (exfalso; subst_vars; exact lt_irrefl _ hsr)
        | (exfalso; subst_vars; exact lt_asymm hsr (by assumption))
    · intro r
      simp only [bt, Matrix.of_apply]
      split_ifs <;> first | exact ht | exact one_ne_zero
  let M0 : ι → Matrix (Fin a) (Fin a) ℂ := fun τ => if τ = τ0 then (Matrix.of fun α s => if s = k then 0 else x τ0 α s) else x τ
  have hcol : ∀ t, (fun τ => x τ * bt t τ) = M0 := by
    intro t
    funext τ
    ext α s
    rw [Matrix.mul_apply]
    by_cases hτ : τ = τ0
    · subst hτ
      simp only [M0, bt, Matrix.of_apply, ↓reduceIte]
      by_cases hs : s = k
      · subst hs
        simp only [↓reduceIte]
        have hterm : ∀ r, x τ α r * (if r = s then t else if r < s then t * v r / v s else 0) = (t / v s) * (x τ α r * v r) := by
          intro r
          by_cases h1 : r = s
          · rw [if_pos h1, h1]; field_simp
          · by_cases h2 : r < s
            · simp only [if_neg h1, if_pos h2]; field_simp
            · have : s < r := lt_of_le_of_ne (not_lt.1 h2) (Ne.symm h1)
              simp only [if_neg h1, if_neg h2, hgt r this]; ring
        rw [Finset.sum_congr rfl fun r _ => hterm r, ← Finset.mul_sum]
        have := congrFun hv α
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
        rw [this, mul_zero]
      · simp only [if_neg hs]
        rw [Finset.sum_eq_single s]
        · simp
        · intro r _ hr; simp [hr]
        · simp
    · simp only [M0, bt, if_neg hτ, Matrix.of_apply]
      rw [Finset.sum_eq_single s]
      · simp
      · intro r _ hr; simp [hr]
      · simp
  have hc : ∀ t, (∏ τ, ∏ r, bt t τ r r ^ w τ r) = t ^ w τ0 k := by
    intro t
    rw [Finset.prod_eq_single τ0]
    · rw [Finset.prod_eq_single k]
      · simp [bt, Matrix.of_apply]
      · intro r _ hr; simp [bt, Matrix.of_apply, hr]
      · simp
    · intro τ _ hτ; simp [bt, Matrix.of_apply, hτ]
    · simp
  have h1 := hw x (bt 1) (hbor 1 one_ne_zero)
  have h2 := hw x (bt 2) (hbor 2 two_ne_zero)
  rw [hcol 1, hc] at h1
  rw [hcol 2, hc, h1, one_pow, one_mul] at h2
  have hm : (2 : ℂ) ^ w τ0 k ≠ 1 := by
    intro h
    have h' : (2 : ℕ) ^ w τ0 k = 1 := by exact_mod_cast h
    rw [Nat.pow_eq_one] at h'
    have := hpos k
    omega
  have h3 : ((2 : ℂ) ^ w τ0 k - 1) * eval (pt x) P = 0 := by linear_combination -h2
  exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hm)
end Formalism.L2.KerInert.SharpPolyP
