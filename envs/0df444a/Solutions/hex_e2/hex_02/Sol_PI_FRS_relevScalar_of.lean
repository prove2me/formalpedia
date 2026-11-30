-- Prove2me | solution 1 for PI.FRS.relevScalar_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:26:28.422483+00:00
-- url     : https://prove2.me/submissions/e9bc2d29-199f-491f-b1b0-acf01f70a0fb

import Mathlib
import Definitions.hex_f1.hex_2a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_XvMemLieN
import Definitions.hex_f0.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_Assemble
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_af.hex_40.Thm_P2M_PI_FRS_ell__xv_80925d4e5801
import Theorems.hex_96.hex_a3.Thm_PI_FRS_Xa_eq_of_same
import Theorems.hex_5a.hex_f4.Thm_PI_FRS_c_ne_zero_of_same
import Theorems.hex_b5.hex_de.Thm_PI_FRS_e_mem_Xa
import Theorems.hex_a1.hex_36.Thm_PI_FRS_ell_xv
import Theorems.hex_60.hex_dc.Thm_PI_FRS_fvec_castSucc
import Theorems.hex_f6.hex_fa.Thm_PI_FRS_fvec_indep
import Theorems.hex_24.hex_3a.Thm_PI_FRS_hT_Xa_of
import Theorems.hex_97.hex_1e.Thm_PI_FRS_xv_mem_LieN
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
open PI PI.FRS
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.IdCell
namespace PI.FRS
theorem _root_.solution (hD : DualExists) (hA : CoefAdd) (hS : CoefSmul) (hE : CoefE)
    (hL : CoefLow) (E K : Type) [Field E] [NumberField E] [StarRing E] [Field K] [Algebra K E] :
    RelevScalar E K := by
  intro S r T T' F F' c htr hT0 _ hs hrel
  have key : ∀ i : Fin r, c i.succ = c i.castSucc := by
    intro i
    have hir := i.2
    have hc := c_ne_zero_of_same F F' c hs i
    have hXa := Xa_eq_of_same F F' c hs
    have hrat : ∀ a : E,
        Algebra.trace K E a = Algebra.trace K E (c i.succ * a * (c i.castSucc)⁻¹) := by
      intro a
      obtain ⟨v, hv⟩ := hD E S (r + 1) F.fvec (fvec_indep F hT0) (Pi.single i.succ (star a))
      have hvf : ∀ k, S.hT v (F.fvec k) = star ((Pi.single i.succ (star a) : Fin (r + 1) → E) k) := by
        intro k
        rw [← S.herm.eq (F.fvec k) v, hv k, starRingEnd_apply]
      have hva : S.hT v (F.fvec i.succ) = a := by
        rw [hvf]
        simp
      have hv0 : ∀ y ∈ F.Xa (i.val + 1), S.hT v y = 0 := by
        refine hT_Xa_of F v _ (fun j hj => ?_)
        rw [← fvec_castSucc, hvf, Pi.single_apply, if_neg, star_zero]
        intro h
        have h' := congrArg Fin.val h
        rw [Fin.val_castSucc, Fin.val_succ] at h'
        omega
      have hF := xv_mem_LieN F i.val (F.e i) v (e_mem_Xa F (by omega)) hv0
      have hF' := xv_mem_LieN F' i.val (F.e i) v
        (by rw [hXa (i.val + 1) (by omega)]; exact e_mem_Xa F (by omega))
        (by rw [hXa (i.val + 1) (by omega)]; exact hv0)
      have h := hrel _ ⟨hF, hF'⟩
      unfold FlagG.dpsi at h
      rw [ell_xv hS hE F i v, hva] at h
      have h' := ell'_xv hA hS hE hL F F' c hs i v hv0
      rw [hva] at h'
      have h'' : F'.ell (xv S (F.e i) v) = c i.succ * a * (c i.castSucc)⁻¹ := by
        rw [← h', mul_assoc, mul_inv_cancel₀ hc, mul_one]
      rw [h, h'']
    have hzero : ∀ a : E, Algebra.trace K E ((c i.succ * (c i.castSucc)⁻¹ - 1) * a) = 0 := by
      intro a
      rw [sub_mul, one_mul, map_sub,
        show c i.succ * (c i.castSucc)⁻¹ * a = c i.succ * a * (c i.castSucc)⁻¹ by ring,
        ← hrat a, sub_self]
    have h1 := htr _ hzero
    rw [sub_eq_zero] at h1
    exact (mul_inv_eq_one₀ hc).1 h1
  intro i
  induction i using Fin.reverseInduction with
  | last => rfl
  | cast j ih => rw [← key j]; exact ih
end PI.FRS
