-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Nil.Orb.BModbound.modBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:14:11.326198+00:00
-- url     : https://prove2.me/submissions/d7a68c8e-07a3-4923-9d87-895d89682ff2

import Definitions.hex_99.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusBounds_ModulEq
import Definitions.hex_ed.hex_a5.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusBounds_Imports
import Definitions.hex_a5.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusBounds_DetSurj
import Definitions.hex_f8.hex_e0.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusBounds_LaurentCoeffZero
import Definitions.hex_96.hex_8f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusBounds_NabsPow
import Theorems.hex_bf.hex_a3.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_nabs_mul
import Theorems.hex_11.hex_e9.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_nabs_pow
import Theorems.hex_ef.hex_94.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_nabs_pos
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_8c.hex_05.Thm_GlobalTheory_SplitWeil_Model_nabs_mul
import Theorems.hex_dd.hex_80.Thm_GlobalTheory_SplitWeil_Model_nabs_pos
import Theorems.hex_19.hex_f1.Thm_GlobalTheory_SplitWeil_nabs_mul
import Theorems.hex_b1.hex_39.Thm_GlobalTheory_SplitWeil_nabs_pos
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
import Theorems.hex_aa.hex_12.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_det_split
import Theorems.hex_5c.hex_37.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_det_sq
import Theorems.hex_7c.hex_b2.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_mem_C_iff
import Theorems.hex_4a.hex_5f.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_modul_eq
import Theorems.hex_57.hex_18.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_ratio
import Theorems.hex_92.hex_14.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_wt
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
open Matrix Module ValuativeRel MeasureTheory GroundTheory.Automorphic.GLnLocal
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb PositivityTheory.RgUd.T.Nil.Orb.BModbound
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.T.Nil.Orb.BModbound
theorem _root_.solution [CharZero k] : ModBound (k := k) := by
  intro n Z hCR hdB c hc p P w hp hnil hv hT hU
  set x := p.1 - c with hx_def
  have hcB : c ∈ Bz Z := fun a ha => hCR.1 a ha c hc
  have hxB : x ∈ Bz Z := by
    intro a ha
    have h1 : a * p.1 = p.1 * a := hp a ha
    have h2 : a * c = c * a := hcB a ha
    rw [hx_def, mul_sub, sub_mul, h1, h2]
  let Dg : kˣ → GL (Fin n) k := fun t => P * ⟨diagonal (fun i => ((t ^ w i : kˣ) : k)),
    diagonal (fun i => (((t ^ w i)⁻¹ : kˣ) : k)),
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact Units.mul_inv _,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact Units.inv_mul _⟩ * P⁻¹
  have hDg : ∀ t, ((Dg t : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) =
      ((P : Matrix (Fin n) (Fin n) k) * diagonal fun i => ((t ^ w i : kˣ) : k)) *
        ((P⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) := fun t => rfl
  have hGz : ∀ t, Dg t ∈ Gz Z := fun t a ha => (hT t).1 a ha
  have hgx : ∀ t : kˣ, ((Dg t : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) * x *
      (((Dg t)⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) = (t : k) • x := by
    intro t
    have h2 : ((Dg t : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) * x =
        (t : k) • (x * ((Dg t : GL (Fin n) k) : Matrix (Fin n) (Fin n) k)) := (hT t).2.1
    rw [h2, smul_mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  have hgv : ∀ t, ((Dg t : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) *ᵥ p.2 = p.2 := fun t => (hT t).2.2
  obtain ⟨m, hm⟩ := wt P w (cAv Z x p.2)
    (fun t y hy => cAv_inv Z x p.2 (Dg t) (hGz t) t t.ne_zero (hgx t) (hgv t) y hy) (by
      intro y hy
      rw [cAv, Submodule.mem_map] at hy
      obtain ⟨a, ha, rfl⟩ := hy
      have ha1 : a ∈ Bz Z := ha.1
      have ha2 : a * x = x * a := ha.2
      have hac : a * c = c * a := (ha1 c hc).symm
      have hap : a * p.1 = p.1 * a := by
        have h3 := ha2
        rw [hx_def, mul_sub, sub_mul, hac] at h3
        exact sub_left_inj.mp h3
      obtain ⟨u, hu1, hu2⟩ := hU a (fun z hz => ha1 z hz) hap
      exact ⟨u, by simpa [mulVecR] using hu1, hu2⟩)
  have hZA : Subalgebra.toSubmodule Z ≤ cA Z x := fun z hz => ⟨fun a ha => hCR.1 a ha z hz, hxB z hz⟩
  have hAC : cA Z x ≤ Subalgebra.toSubmodule (Subalgebra.centralizer k (Z : Set (Matrix (Fin n) (Fin n) k))) :=
    fun a ha => (mem_C_iff Z a).mpr ha.1
  have hfA := Submodule.finrank_mono hAC
  rw [Subalgebra.finrank_toSubmodule] at hfA
  have hd0 : 0 < dB0 Z := hdB
  unfold dB0 at hd0
  have hlt : finrank k (Subalgebra.toSubmodule Z) < finrank k (cA Z x) := by
    by_cases hx0 : x = 0
    · have hCA : Subalgebra.toSubmodule (Subalgebra.centralizer k (Z : Set (Matrix (Fin n) (Fin n) k))) ≤ cA Z x :=
        fun a ha => ⟨(mem_C_iff Z a).mp ha, by simp [hx0]⟩
      have h1 := Submodule.finrank_mono hCA
      rw [Subalgebra.finrank_toSubmodule] at h1
      rw [Subalgebra.finrank_toSubmodule]
      omega
    · apply Submodule.finrank_lt_finrank_of_lt
      refine lt_of_le_of_ne hZA ?_
      intro heq
      have hxA : x ∈ cA Z x := ⟨hxB, rfl⟩
      rw [← heq] at hxA
      have hxZ : x ∈ Z := hxA
      haveI := hCR.2
      have hnZ : IsNilpotent (⟨x, hxZ⟩ : Z) := by
        obtain ⟨N, hN⟩ := hnil
        exact ⟨N, Subtype.ext (by simpa using hN)⟩
      exact hx0 (congrArg Subtype.val hnZ.eq_zero)
  rw [Subalgebra.finrank_toSubmodule] at hlt
  set D := finrank k ↥(Subalgebra.centralizer k (Z : Set (Matrix (Fin n) (Fin n) k))) - finrank k ↥(cA Z x) with hD_def
  have hD : D < dB0 Z := by
    unfold dB0
    omega
  have hDr : (D : ℝ) < (dB0 Z : ℝ) := by exact_mod_cast hD
  refine ⟨(D : ℝ) / 2 - m, ?_, ?_⟩
  · have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  intro t _
  obtain ⟨K, L, u, hu, hK1, hK2, hK3, hL1, hL2, hL3, hL4, hmod⟩ :=
    modul_eq (fun V γ hγ φ X Y hX hY => ratio V γ hγ φ X Y hX hY) Z hCR c hc p hp (Dg t) (hGz t) t
      t.ne_zero (hgx t) (hgv t)
  refine ⟨K, L, Dg t, hK1, hK2, hK3, hL1, hL2, hL3, hL4, hDg t, ?_⟩
  rw [hmod]
  have hsplit := det_split Z x p.2 (Dg t) (hGz t) t t.ne_zero (hgx t) (hgv t)
  have hsq := det_sq Z hCR x hxB (Dg t) (hGz t) t t.ne_zero (hgx t)
  have hw : LinearMap.det ((toLin' ((Dg t : GL (Fin n) k) : Matrix (Fin n) (Fin n) k)).restrict
      (cAv_inv Z x p.2 (Dg t) (hGz t) t t.ne_zero (hgx t) (hgv t))) = (t : k) ^ m := hm t
  rw [hsplit, ← hu, hw] at hsq
  have hunit : (u * t ^ m) ^ 2 = t ^ D := Units.ext (by push_cast; exact hsq)
  have hn := congrArg (GlobalTheory.SplitWeil.nabs k) hunit
  rw [nabs_pow, nabs_mul, nabs_pow, nabs_pow] at hn
  have hr := nabs_pos t
  have hs := nabs_pos u
  have key : GlobalTheory.SplitWeil.nabs k u * GlobalTheory.SplitWeil.nabs k t ^ m =
      GlobalTheory.SplitWeil.nabs k t ^ ((D : ℝ) / 2) := by
    rw [← pow_left_inj₀ (by positivity) (by positivity) two_ne_zero, hn,
      ← Real.rpow_natCast (GlobalTheory.SplitWeil.nabs k t ^ ((D : ℝ) / 2)) 2, ← Real.rpow_mul hr.le,
      ← Real.rpow_natCast (GlobalTheory.SplitWeil.nabs k t) D]
    congr 1
    push_cast
    ring
  rw [Real.inv_rpow hr.le, Real.rpow_sub hr, Real.rpow_natCast, ← key]
  field_simp
end PositivityTheory.RgUd.T.Nil.Orb.BModbound
