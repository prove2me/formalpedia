-- Prove2me | solution 1 for GlobalTheory.XcSplit.prime_not_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:05:35.122492+00:00
-- url     : https://prove2.me/submissions/c9db39b5-1d20-4db8-8bcb-9d61f872c1ce

import Mathlib
import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SameOffRefl
import Definitions.hex_1e.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOne
import Definitions.hex_3e.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ToLEInvApply
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_c2.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimeNotStable
import Theorems.hex_fa.hex_6e.Thm_GlobalTheory_XcSplit_approx
import Theorems.hex_20.hex_25.Thm_GlobalTheory_XcSplit_exists_frac
import Theorems.hex_c2.hex_d4.Thm_Formalism_ELL_EulerSeries_exists_inv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_4e.hex_6e.Thm_Formalism_L2_G_Cmp_yK_apply
import Theorems.hex_bf.hex_63.Thm_Formalism_L2_G_setting
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_4a.hex_e7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TmLin_apply
import Theorems.hex_64.hex_3b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TminusLin_apply
import Theorems.hex_8f.hex_d5.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLinF_apply
import Theorems.hex_4f.hex_7c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLin_apply
import Theorems.hex_ab.hex_c8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtuLin_apply
import Theorems.hex_ae.hex_1c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ZopLin_apply
import Theorems.hex_27.hex_da.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ecalLin_apply
import Theorems.hex_df.hex_d7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_yvLin_apply
import Theorems.hex_7c.hex_01.Thm_Formalism_MainNotions_G_CmpJ_scaleE_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
import Theorems.hex_66.hex_27.Thm_PI_SplitIntLoc_Proof_approx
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
attribute [local simp] Formalism.L2.G.Cmp.yK_apply
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TmLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TminusLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLinF_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtuLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ZopLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ecalLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.yvLin_apply
attribute [local simp] Formalism.MainNotions.G.CmpJ.scaleE_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG Formalism.L2.DIV Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
open scoped WithZero
noncomputable section
open GlobalTheory GlobalTheory.XcSplit
open Topology
namespace GlobalTheory.XcSplit
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n p : ℕ) (G : GAtP p) (A : LocAt F E n G) (J : Matrix (Fin n) (Fin n) E) [Fact p.Prime], LocGood σ J A → LocInt A → SplAlg A → ∀ v (P : HeightOneSpectrum (𝓞 E)), PrimeOf p (G.P.W v) (A.iw v) P → ∃ a b : 𝓞 E, (b : E) = σ (a : E) ∧ a ∈ P.asIdeal ∧ b ∉ P.asIdeal := by
  intro F E _ _ _ _ _ σ n p G A J _ hG hI hS v P hP
  classical
  haveI hfr := (G.P.setting v).frac_alt
  have hinjW : Function.Injective (algebraMap (G.P.W v) (G.P.Qq v)) := IsFractionRing.injective _ _
  let ν : Valuation E ℤᵐ⁰ := (Valued.v : Valuation ((A.pl v).1.adicCompletion F) ℤᵐ⁰).comap (A.phE v)
  have hν : ∀ x : E, ν x = Valued.v ((A.spl v (x ⊗ₜ[F] (1 : (A.pl v).1.adicCompletion F))).1) := by
    intro x; rfl
  have hνiw : ∀ x : E, ν x = Valued.v (A.eQ v (A.iw v x)) := by
    intro x; simp [ν, LocAt.iw]

  have hleW : ∀ y : G.P.W v, Valued.v (A.eQ v (algebraMap _ _ y)) ≤ 1 := fun y => (hI v _).1 ⟨y, rfl⟩
  have hunitW : ∀ y : G.P.W v, IsUnit y → Valued.v (A.eQ v (algebraMap _ _ y)) = 1 := by
    intro y hy
    obtain ⟨z, hz⟩ := hy.exists_right_inv
    have h1 : Valued.v (A.eQ v (algebraMap _ _ y)) * Valued.v (A.eQ v (algebraMap _ _ z)) = 1 := by
      rw [← Valuation.map_mul, ← map_mul, ← map_mul, hz, map_one, map_one, Valuation.map_one]
    refine le_antisymm (hleW y) ?_
    calc (1 : ℤᵐ⁰) = _ := h1.symm
      _ ≤ Valued.v (A.eQ v (algebraMap _ _ y)) * 1 := by gcongr; exact hleW z
      _ = _ := mul_one _
  have hnunitW : ∀ y : G.P.W v, ¬ IsUnit y → Valued.v (A.eQ v (algebraMap _ _ y)) < 1 := by
    intro y hy
    refine lt_of_le_of_ne (hleW y) (fun h1 => hy ?_)
    have hq0 : A.eQ v (algebraMap _ _ y) ≠ 0 := by
      intro h0; rw [h0, Valuation.map_zero] at h1; exact zero_ne_one h1
    obtain ⟨z, hz⟩ := (hI v ((A.eQ v).symm (A.eQ v (algebraMap _ _ y))⁻¹)).2 (by
      rw [RingEquiv.apply_symm_apply]
      show Valued.v (A.eQ v (algebraMap _ _ y))⁻¹ ≤ 1
      rw [map_inv₀, h1, inv_one])
    refine IsUnit.of_mul_eq_one z (hinjW ?_)
    rw [map_mul, map_one, hz]
    apply (A.eQ v).injective
    rw [map_mul, RingEquiv.apply_symm_apply, map_one]
    exact mul_inv_cancel₀ hq0
  have hdvdW : ∀ y : G.P.W v, (p : G.P.W v) ∣ y ↔ ¬ IsUnit y := by
    intro y
    have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 (G.P.setting v).p_unif
    rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, hmax, Ideal.mem_span_singleton]

  have hle : ∀ a : 𝓞 E, ν (algebraMap (𝓞 E) E a) ≤ 1 := by
    intro a
    obtain ⟨y, hy, -⟩ := hP a
    change ν (a : E) ≤ 1
    rw [hνiw, hy]; exact hleW y
  have hmem : ∀ a : 𝓞 E, a ∈ P.asIdeal ↔ ν (a : E) < 1 := by
    intro a
    obtain ⟨y, hy, hiff⟩ := hP a
    rw [hiff, hdvdW, hνiw, hy]
    exact ⟨hnunitW y, fun h hu => (ne_of_lt h) (hunitW y hu)⟩
  have hunit : ∀ s : 𝓞 E, s ∉ P.asIdeal → ν (s : E) = 1 :=
    fun s hs => le_antisymm (hle s) (not_lt.1 (fun h => hs ((hmem s).2 h)))

  have hσ : ∀ x : E, ν (σ x) = Valued.v ((A.spl v (x ⊗ₜ[F] (1 : (A.pl v).1.adicCompletion F))).2) := by
    intro x
    have h := hG.sig v (x ⊗ₜ[F] (1 : (A.pl v).1.adicCompletion F))
    have h2 : sigR σ ((A.pl v).1.adicCompletion F) (x ⊗ₜ[F] (1 : (A.pl v).1.adicCompletion F)) =
        (σ x) ⊗ₜ[F] (1 : (A.pl v).1.adicCompletion F) := by
      simp [sigR]
    rw [h2] at h
    rw [hν, h]
    simp [swapR]
  by_contra hcon
  push_neg at hcon
  let σO : 𝓞 E →+* 𝓞 E := NumberField.RingOfIntegers.mapRingHom (σ : E →+* E)
  have hσP : ∀ a : 𝓞 E, a ∈ P.asIdeal → σO a ∈ P.asIdeal := fun a ha => hcon a (σO a) rfl ha
  have hσs : ∀ s : 𝓞 E, s ∉ P.asIdeal → σO s ∉ P.asIdeal := by
    intro s hs hs'
    obtain ⟨t, i, hi, hti⟩ := P.isMaximal.exists_inv hs
    have h1 : σO t * σO s + σO i = 1 := by rw [← map_mul, ← map_add, hti, map_one]
    have h2 : (1 : 𝓞 E) ∈ P.asIdeal := h1 ▸ add_mem (Ideal.mul_mem_left _ _ hs') (hσP i hi)
    exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h2)

  obtain ⟨x, hx1, hx2⟩ := approx (HeightOneSpectrum.denseRange_algebraMap F (A.pl v).1) (A.spl v) (hS v)
    ((A.spl v).symm (0, 1)) 1 one_ne_zero
  rw [RingEquiv.apply_symm_apply, Valuation.map_one] at hx1 hx2
  have hνx : ν x < 1 := by rw [hν]; simpa using hx1
  have hν2 : Valued.v ((A.spl v (x ⊗ₜ[F] (1 : (A.pl v).1.adicCompletion F))).2) = 1 := by
    have := Valuation.map_eq_of_sub_lt (Valued.v : Valuation ((A.pl v).1.adicCompletion F) ℤᵐ⁰)
      (x := 1) (by simpa using hx2)
    simpa using this
  obtain ⟨a, s, hs, hxs⟩ := exists_frac (hp := P.isPrime) ν P.asIdeal P.ne_bot hle
    (fun a ha => (hmem a).1 ha) x hνx.le
  have hxs' : x * (s : E) = (a : E) := hxs
  have ha : a ∈ P.asIdeal := by
    rw [hmem, ← hxs', Valuation.map_mul, hunit s hs, mul_one]; exact hνx
  have h2a : Valued.v ((A.spl v ((a : E) ⊗ₜ[F] (1 : (A.pl v).1.adicCompletion F))).2) < 1 := by
    rw [← hσ]; exact (hmem (σO a)).1 (hσP a ha)
  have h2s : Valued.v ((A.spl v ((s : E) ⊗ₜ[F] (1 : (A.pl v).1.adicCompletion F))).2) = 1 := by
    rw [← hσ]; exact hunit (σO s) (hσs s hs)
  have hprod : (A.spl v (x ⊗ₜ[F] (1 : (A.pl v).1.adicCompletion F))).2 *
      (A.spl v ((s : E) ⊗ₜ[F] (1 : (A.pl v).1.adicCompletion F))).2 =
      (A.spl v ((a : E) ⊗ₜ[F] (1 : (A.pl v).1.adicCompletion F))).2 := by
    rw [← Prod.snd_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, hxs']
  have h3 := congrArg (Valued.v : Valuation ((A.pl v).1.adicCompletion F) ℤᵐ⁰) hprod
  rw [Valuation.map_mul, hν2, h2s, one_mul] at h3
  exact (ne_of_lt h2a) h3.symm
end GlobalTheory.XcSplit
