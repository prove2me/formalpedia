-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.scal_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:05:44.670581+00:00
-- url     : https://prove2.me/submissions/c9bd1e7e-08a4-4c09-b7eb-ace26ea2262e

import Definitions.hex_18.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_UnitriangularFrameLift
import Definitions.hex_52.hex_b0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdScal
import Theorems.hex_88.hex_16.Thm_Formalism_MainNotions_BridgeLemma_scal_e_notMem
import Theorems.hex_00.hex_bc.Thm_Formalism_MainNotions_BridgeLemma_scal_xv_val
import Theorems.hex_24.hex_b7.Thm_Formalism_MainNotions_BridgeLemma_scal_mem_LieN
import Theorems.hex_e9.hex_cf.Thm_Formalism_MainNotions_BridgeLemma_scal_ell
import Theorems.hex_3d.hex_46.Thm_Formalism_MainNotions_BridgeLemma_scal_exists_v
import Theorems.hex_c9.hex_be.Thm_Formalism_MainNotions_BridgeLemma_scal_alg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_be.hex_82.Thm_Formalism_MainNotions_BridgeLemma_geo_X_fvec
import Theorems.hex_ce.hex_19.Thm_Formalism_MainNotions_BridgeLemma_geo_e_mem_Xa
import Theorems.hex_7b.hex_41.Thm_Formalism_MainNotions_BridgeLemma_geo_fvec_cast
import Theorems.hex_f7.hex_cd.Thm_Formalism_MainNotions_BridgeLemma_tie_X_eq_Xa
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S Formalism.BasicNotions Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (K : Type) [Field K] [Algebra K E] (F F' : FlagG S r T)
    (htr : ∀ x : E, algebraMap K E (Algebra.trace K E x) = x + star x)
    (hXa : ∀ j, F'.Xa j = F.Xa j) (hrel : Relevant K F F')
    (cs : Fin (r + 1) → E) (hcs : ∀ p, F'.fvec p - cs p • F.fvec p ∈ F.Xa p.val)
    (hfn : ∀ i : Fin r, F.fvec i.succ ∉ F.Xa (i.val + 1)) (i : Fin r) : cs i.succ = cs i.castSucc := by
  have hX : F'.X = F.X := by rw [tie_X_eq_Xa, tie_X_eq_Xa, hXa]
  have heX : F.e i ∈ F.X := Submodule.subset_span ⟨i, rfl⟩
  have hci0 := hcs i.castSucc
  rw [geo_fvec_cast, geo_fvec_cast] at hci0
  have hci0' : F'.e i - cs i.castSucc • F.e i ∈ F.Xa i.val := hci0
  have hci : cs i.castSucc ≠ 0 := by
    intro h0
    rw [h0, zero_smul, sub_zero, ← hXa] at hci0'
    exact scal_e_notMem F' i hci0'
  have key : ∀ v : S.V, (∀ x ∈ F.Xa (i.val + 1), S.hT v x = 0) →
      S.hT v (F.fvec i.succ) + star (S.hT v (F.fvec i.succ)) =
        (cs i.succ * (cs i.castSucc)⁻¹) * S.hT v (F.fvec i.succ) +
          star ((cs i.succ * (cs i.castSucc)⁻¹) * S.hT v (F.fvec i.succ)) := by
    intro v hv
    have mF := scal_mem_LieN F i v hv
    have mF' : xv S (F.e i) v ∈ F'.LieN :=
      ⟨mF.1, fun a ha1 har x hx => by rw [hXa] at hx ⊢; exact mF.2.1 a ha1 har x hx,
        fun x hx => by rw [hX] at hx ⊢; exact mF.2.2 x hx⟩
    have eF : F.ell (xv S (F.e i) v) = S.hT v (F.fvec i.succ) * 1 :=
      scal_ell F _ i (F.e i) 1 0 (Submodule.zero_mem _) (by simp) (fun p => S.hT v (F.fvec p))
        (fun p => scal_xv_val _ _ _ (geo_X_fvec F _ heX p))
        (fun p hp => hv _ (by
          have hpr : p.val < r := lt_of_le_of_lt hp i.isLt
          have e : p = Fin.castSucc ⟨p.val, hpr⟩ := Fin.ext rfl
          rw [e, geo_fvec_cast]
          exact geo_e_mem_Xa F _ _ (Nat.lt_succ_of_le hp)))
    have eF' : F'.ell (xv S (F.e i) v) = S.hT v (F'.fvec i.succ) * (cs i.castSucc)⁻¹ :=
      scal_ell F' _ i (F.e i) (cs i.castSucc)⁻¹ (-((cs i.castSucc)⁻¹ • (F'.e i - cs i.castSucc • F.e i)))
        (by rw [hXa]; exact Submodule.neg_mem _ (Submodule.smul_mem _ _ hci0'))
        (by rw [smul_sub, smul_smul, inv_mul_cancel₀ hci, one_smul]; abel)
        (fun p => S.hT v (F'.fvec p))
        (fun p => scal_xv_val _ _ _ (geo_X_fvec F' _ (by rw [hX]; exact heX) p))
        (fun p hp => hv _ (by
          have hpr : p.val < r := lt_of_le_of_lt hp i.isLt
          have e : p = Fin.castSucc ⟨p.val, hpr⟩ := Fin.ext rfl
          rw [e, geo_fvec_cast, ← hXa]
          exact geo_e_mem_Xa F' _ _ (Nat.lt_succ_of_le hp)))
    have hγ : S.hT v (F'.fvec i.succ) = cs i.succ * S.hT v (F.fvec i.succ) := by
      have hd := hv _ (hcs i.succ)
      rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hd
      exact hd
    have hR : Algebra.trace K E (F.ell (xv S (F.e i) v)) = Algebra.trace K E (F'.ell (xv S (F.e i) v)) :=
      hrel _ ⟨mF, mF'⟩
    have hR' := congrArg (algebraMap K E) hR
    rw [htr, htr, eF, eF', hγ, mul_one] at hR'
    have e2 : cs i.succ * S.hT v (F.fvec i.succ) * (cs i.castSucc)⁻¹ =
        (cs i.succ * (cs i.castSucc)⁻¹) * S.hT v (F.fvec i.succ) := by ring
    rw [e2] at hR'
    exact hR'
  obtain ⟨v0, hv0, hk0⟩ := scal_exists_v (F.Xa (i.val + 1)) (F.fvec i.succ) (hfn i)
  have hρ : cs i.succ * (cs i.castSucc)⁻¹ = 1 := by
    apply scal_alg
    intro κ
    have h := key (star (κ / S.hT v0 (F.fvec i.succ)) • v0) (fun x hx => by
      rw [map_smulₛₗ, LinearMap.smul_apply, hv0 x hx, smul_zero])
    have e : S.hT (star (κ / S.hT v0 (F.fvec i.succ)) • v0) (F.fvec i.succ) = κ := by
      rw [map_smulₛₗ, LinearMap.smul_apply, starRingEnd_apply, star_star, smul_eq_mul, div_mul_cancel₀ _ hk0]
    rw [e] at h
    exact h
  field_simp at hρ
  exact hρ
end Formalism.MainNotions.BridgeLemma
