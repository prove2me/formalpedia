-- Prove2me | solution 1 for Formalism.L2.DIV.lc_bwd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:35:26.981092+00:00
-- url     : https://prove2.me/submissions/3911deab-0e6c-445a-81b8-64d492f01e34

import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_5e.hex_1a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LevelSubgroupFiniteAdelicStandard
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_6a.hex_2c.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEasy
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Theorems.hex_a1.hex_08.Thm_Formalism_L2_DIV_resS_eq_zero_of_prV
import Theorems.hex_37.hex_35.Thm_Formalism_L2_DIV_lc_prV_hat
import Theorems.hex_1c.hex_0d.Thm_Formalism_L2_DIV_lc_IE_loc
import Theorems.hex_f8.hex_cb.Thm_Formalism_L2_DIV_lc_frame_mem
import Theorems.hex_49.hex_42.Thm_Formalism_L2_DIV_lc_frGL_coe
import Theorems.hex_5a.hex_2f.Thm_Formalism_L2_DIV_lc_one_coe
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_ec.hex_b7.Thm_Formalism_UG_P_afsplit_prV_IE
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open Formalism Formalism.L2 Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (hc : CMData F E) (S : HSpace E) (L : Submodule (𝓞 E) (Fin S.rank → E))
    (β : GL (Fin S.rank) (E ⊗[F] Af F)) (hβ : IsFrame β L) (g : ℕ) (PP : Pl E) (hg : (g : 𝓞 E) ∈ PP.asIdeal)
    (y : GL (Fin S.rank) (intAf F E))
    (h : InPrinc hc S (underPl F PP) g L (bc (prV (E := E) (underPl F PP)) (frGL β y))) :
    bc (resS F PP) y = 1 := by
  classical
  set v := underPl F PP with hv
  apply Units.ext
  ext k j
  set ej : Fin S.rank → E ⊗[F] Af F := Pi.single j 1 with hej
  have hejS : ∀ i, ej i ∈ intAf F E := by
    intro i
    by_cases hij : i = j
    · subst hij; rw [hej, Pi.single_eq_same]; exact one_mem _
    · rw [hej, Pi.single_eq_of_ne hij]; exact zero_mem _
  set B : Matrix (Fin S.rank) (Fin S.rank) (E ⊗[F] Af F) := (β : Matrix (Fin S.rank) (Fin S.rank) (E ⊗[F] Af F))
    with hB
  set Bi : Matrix (Fin S.rank) (Fin S.rank) (E ⊗[F] Af F) :=
    ((β⁻¹ : GL (Fin S.rank) (E ⊗[F] Af F)) : Matrix (Fin S.rank) (Fin S.rank) (E ⊗[F] Af F)) with hBi
  set Y : Matrix (Fin S.rank) (Fin S.rank) (E ⊗[F] Af F) :=
    (y : Matrix (Fin S.rank) (Fin S.rank) (intAf F E)).map (intAf F E).subtype with hY
  set X : Matrix (Fin S.rank) (Fin S.rank) (E ⊗[F] Af F) :=
    ((frGL β y : GL (Fin S.rank) (E ⊗[F] Af F)) : Matrix (Fin S.rank) (Fin S.rank) (E ⊗[F] Af F)) with hX
  have hXe : X = B * Y * Bi := lc_frGL_coe β y
  have hBiB : Bi * B = 1 := Units.inv_mul β
  set u : Fin S.rank → E ⊗[F] Af F := B *ᵥ ej with hu
  have huL : u ∈ hatL (F := F) L := lc_frame_mem hβ ej hejS
  obtain ⟨z, hz, e⟩ := h.2 _ (lc_prV_hat v L u huL)
  set z' : Fin S.rank → E ⊗[F] Af F := fun i => Formalism.UG.P.afsplitIE v (z i) with hz'
  have hz'L : z' ∈ hatL (F := F) L := lc_IE_loc v L z hz
  have hcS : ∀ i, (Bi *ᵥ z') i ∈ intAf F E := (hβ z').1 hz'L
  set d : Fin S.rank → E ⊗[F] Af F := X *ᵥ u - u - g • z' with hd
  have hd0 : (prV (E := E) v) ∘ d = 0 := by
    funext i
    show prV (E := E) v ((X *ᵥ u) i - u i - g • z' i) = 0
    rw [map_sub, map_sub, map_nsmul, RingHom.map_mulVec, hz', Formalism.UG.P.afsplit_prV_IE]
    have e' := congrFun e i
    rw [Nat.cast_smul_eq_nsmul] at e'
    have e2 : (X.map (prV (E := E) v) *ᵥ ((prV (E := E) v) ∘ u)) i - prV (E := E) v (u i) = g • z i := e'
    rw [e2, sub_self]
  have hBd : Bi *ᵥ d = Y *ᵥ ej - ej - g • (Bi *ᵥ z') := by
    rw [hd, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, hu, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hBiB, Matrix.one_mulVec, hXe]
    congr 2
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hBiB, Matrix.one_mul, Matrix.mul_assoc, hBiB, Matrix.mul_one]
  have h0 : prV (E := E) v ((Bi *ᵥ d) k) = 0 := by
    rw [RingHom.map_mulVec, hd0, Matrix.mulVec_zero]; rfl
  set s : intAf F E := (y : Matrix (Fin S.rank) (Fin S.rank) (intAf F E)) k j -
    (1 : Matrix (Fin S.rank) (Fin S.rank) (intAf F E)) k j - g • (⟨(Bi *ᵥ z') k, hcS k⟩ : intAf F E) with hs
  have hsc : ((s : intAf F E) : E ⊗[F] Af F) = (Bi *ᵥ d) k := by
    rw [hBd]
    show _ = (Y *ᵥ ej) k - ej k - g • (Bi *ᵥ z') k
    rw [hej, Matrix.mulVec_single_one]
    have h1 : (Pi.single j (1 : E ⊗[F] Af F) : Fin S.rank → E ⊗[F] Af F) k =
        (1 : Matrix (Fin S.rank) (Fin S.rank) (E ⊗[F] Af F)) k j := by
      rw [Matrix.one_apply, Pi.single_apply]
    rw [h1, ← lc_one_coe, hs]
    simp [hY]
  have hres := resS_eq_zero_of_prV PP v rfl s (by rw [hsc]; exact h0)
  have hgk : ((g : ℕ) : kP PP) = 0 := by
    have := Ideal.Quotient.eq_zero_iff_mem.2 hg
    rwa [map_natCast] at this
  rw [hs, map_sub, map_sub, map_nsmul, nsmul_eq_mul, hgk, zero_mul, sub_zero, sub_eq_zero] at hres
  show resS F PP ((y : Matrix (Fin S.rank) (Fin S.rank) (intAf F E)) k j) =
    (1 : Matrix (Fin S.rank) (Fin S.rank) (kP PP)) k j
  rw [hres]
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [hkj]
end Formalism.L2.DIV
