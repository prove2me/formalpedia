-- Prove2me | solution 1 for Formalism.L2.KerInert.weak_approximation_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:17:34.772272+00:00
-- url     : https://prove2.me/submissions/e9e8a4aa-f864-4230-bed7-740996171f3e

import Mathlib
import Definitions.hex_ac.hex_0e.Def_Formalism_PeriodIntegrals_UnimodGenus
import Definitions.hex_f2.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryApproxFin
import Definitions.hex_11.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryApproxFin
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Definitions.hex_27.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWAPlaces
import Theorems.hex_be.hex_4a.Thm_Formalism_L2_KerInert_WAP_loc_eq
import Theorems.hex_d0.hex_40.Thm_Formalism_L2_KerInert_WAP_exists_int_mul
import Theorems.hex_fd.hex_06.Thm_Formalism_L2_KerInert_WAP_cT_sig
import Theorems.hex_7d.hex_4f.Thm_Formalism_L2_KerInert_WAP_map_mem_UPts
import Theorems.hex_be.hex_78.Thm_Formalism_L2_KerInert_WAP_toEquiv_apply
import Theorems.hex_1c.hex_d3.Thm_Formalism_L2_KerInert_WAP_toEquiv_isom
import Theorems.hex_c2.hex_e8.Thm_Formalism_L2_KerInert_WAP_mulVec_loc
import Theorems.hex_92.hex_53.Thm_Formalism_L2_KerInert_WAP_local_step
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ad.hex_8a.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_exists_int_mul
import Theorems.hex_75.hex_22.Thm_Formalism_L2_KerInert_wa_not_isUnit
import Theorems.hex_59.hex_77.Thm_Formalism_L2_KerInert_wa_unitary
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_9b.hex_de.Thm_PI_UnitaryApproxFinWork_exists_int_mul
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
import Theorems.hex_14.hex_5d.Thm_unitary_approximation_finite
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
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
open NumberField IsDedekindDomain TensorProduct Matrix
open Formalism Formalism.L2 Formalism.L2.KerInert
open WAP
namespace Formalism.L2.KerInert
theorem _root_.solution : WAPlaces := by
  intro E _ _ _ hCM p hp n L hyp
  classical
  obtain ⟨P0, hP0m, hP0⟩ := Ideal.exists_le_maximal (Ideal.span {(p : 𝓞 E)})
    (by rw [Ne, Ideal.span_singleton_eq_top]; exact wa_not_isUnit p hp)
  obtain ⟨θ, t, hθt, hθP⟩ := hCM.2.2 P0 hP0m
  have hδ : (θ : E) - star (θ : E) ≠ 0 := by
    intro h0
    apply hθP
    have h1 : (θ : E) = (t : E) := by
      rw [show (t : E) = algebraMap (𝓞 E) E t from rfl, hθt]
      exact sub_eq_zero.mp h0
    rw [show θ = t from RingOfIntegers.ext h1, sub_self]
    exact P0.zero_mem
  have hp0 : (p : 𝓞 (fixF E)) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hfin := Ideal.finite_factors (R := 𝓞 (fixF E)) (I := Ideal.span {(p : 𝓞 (fixF E))})
    (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hp0)
  let T := hfin.toFinset
  let PS := {P : Ideal (𝓞 E) // P.IsMaximal ∧ (p : 𝓞 E) ∈ P}
  have hPp : ∀ P : PS, (p : 𝓞 (fixF E)) ∈ P.1.comap (phi E) := fun P => by
    rw [Ideal.mem_comap, map_natCast]
    exact P.2.2
  let vOf : PS → HeightOneSpectrum (𝓞 (fixF E)) := fun P =>
    { asIdeal := P.1.comap (phi E)
      isPrime := by have := P.2.1.isPrime; exact Ideal.comap_isPrime _ _
      ne_bot := fun h => hp0 (by have := hPp P; rw [h] at this; exact (Ideal.mem_bot).mp this) }
  have hvT : ∀ P : PS, vOf P ∈ T := fun P => by
    rw [Set.Finite.mem_toFinset]
    show (vOf P).asIdeal ∣ _
    rw [Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]
    exact hPp P
  have hyp' : ∀ P : PS, ∃ g ∈ PI.UG.isom (PI.UG.hStd E n),
      PI.UG.gmap g (PI.UG.loc (K := E) P.1 (PI.UG.stdLat E n)) = PI.UG.loc (K := E) P.1 L :=
    fun P => hyp P.1 P.2.1 P.2.2
  choose G hGi hGl using hyp'
  let Gm : HeightOneSpectrum (𝓞 (fixF E)) → Matrix (Fin n) (Fin n) E := fun v =>
    if h : ∃ P : PS, vOf P = v then LinearMap.toMatrix' (G h.choose : PI.UG.Sp E n →ₗ[E] PI.UG.Sp E n) else 1
  have hGm : ∀ v, Gm v ∈ Matrix.unitaryGroup (Fin n) E := fun v => by
    by_cases h : ∃ P : PS, vOf P = v
    · simp only [Gm, dif_pos h]
      exact wa_unitary _ (hGi _)
    · simp only [Gm, dif_neg h]
      exact one_mem _
  let gv : (v : HeightOneSpectrum (𝓞 (fixF E))) → GL (Fin n) (E ⊗[fixF E] v.adicCompletion (fixF E)) := fun v =>
    Units.map (RingHom.mapMatrix (PI.UnitaryApproxDefs.inclE (F := fixF E) (v.adicCompletion (fixF E)))).toMonoidHom
      (glOf (Gm v) (hGm v))
  obtain ⟨c, hc0, hc⟩ := exists_int_mul (insert ((θ : E) - star (θ : E))⁻¹
    ((T ×ˢ (Finset.univ ×ˢ Finset.univ)).image
      (fun q : HeightOneSpectrum (𝓞 (fixF E)) × Fin n × Fin n => Gm q.1 q.2.1 q.2.2)))
  have hD : ((c * c : ℤ) : 𝓞 (fixF E)) ≠ 0 := Int.cast_ne_zero.mpr (mul_ne_zero hc0 hc0)
  obtain ⟨γ, hγ, hcong⟩ := unitary_approximation_finite (fixF E) E (Fin n) (sig E) (1 : Matrix (Fin n) (Fin n) E)
    (fun e => star_star e) ⟨(θ : E), fun h => hδ (by rw [show star (θ : E) = (θ : E) from h, sub_self])⟩
    (PI.UnitaryApproxDefs.cT_one _) (by simp) T gv (fun v _ => map_mem_UPts _ (Gm v) (hGm v))
    ((c * c : ℤ) : 𝓞 (fixF E)) hD
  have hγu : (γ : Matrix (Fin n) (Fin n) E) ∈ Matrix.unitaryGroup (Fin n) E := by
    have h : PI.UnitaryApproxDefs.cT (sig E : E →+* E) (γ : Matrix (Fin n) (Fin n) E) * 1 *
        (γ : Matrix (Fin n) (Fin n) E) = 1 := hγ
    rw [mul_one, cT_sig] at h
    exact Matrix.mem_unitaryGroup_iff'.mpr h
  refine ⟨toEquiv γ, toEquiv_isom γ (Matrix.mem_unitaryGroup_iff'.mp hγu), fun P hPm hpP => ?_⟩
  let P' : PS := ⟨P, hPm, hpP⟩
  have hex : ∃ Q : PS, vOf Q = vOf P' := ⟨P', rfl⟩
  have hQv : vOf hex.choose = vOf P' := hex.choose_spec
  have hGmv : Gm (vOf P') = LinearMap.toMatrix' (G hex.choose : PI.UG.Sp E n →ₗ[E] PI.UG.Sp E n) := by
    simp only [Gm, dif_pos hex]
  have hcomap : hex.choose.1.comap (phi E) = P.comap (phi E) := congrArg HeightOneSpectrum.asIdeal hQv
  have hlocStd := loc_eq hex.choose.1 P hex.choose.2.1.isPrime hPm.isPrime hcomap (PI.UG.stdLat E n)
  have hlocL := loc_eq hex.choose.1 P hex.choose.2.1.isPrime hPm.isPrime hcomap L
  have hGQ : PI.UG.gmap (G hex.choose) (PI.UG.loc (K := E) P (PI.UG.stdLat E n)) = PI.UG.loc (K := E) P L := by
    rw [← hlocStd, ← hlocL]
    exact hGl hex.choose
  have hvT' : vOf P' ∈ T := hvT P'
  have hcG : ∀ i j, ∃ a : 𝓞 E, algebraMap (𝓞 E) E a = (c : E) * Gm (vOf P') i j := fun i j =>
    hc (Gm (vOf P') i j) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(vOf P', i, j), by simp [hvT'], rfl⟩))
  have hcδ := hc _ (Finset.mem_insert_self _ _)
  have hcg : ∀ i j, ∃ s ∈ PI.UnitaryApproxDefs.tensInt (F := fixF E) ((vOf P').adicCompletion (fixF E))
        (PI.UnitaryApproxDefs.intOE E) ((vOf P').adicCompletionIntegers (fixF E)).toSubring,
        PI.UnitaryApproxDefs.inclE (F := fixF E) ((vOf P').adicCompletion (fixF E)) (Gm (vOf P') i j) -
          PI.UnitaryApproxDefs.inclE (F := fixF E) ((vOf P').adicCompletion (fixF E)) ((γ : Matrix (Fin n) (Fin n) E) i j) =
        PI.UnitaryApproxDefs.inclE (F := fixF E) ((vOf P').adicCompletion (fixF E)) ((c * c : ℤ) : E) * s := by
    intro i j
    obtain ⟨s, hs, h⟩ := hcong (vOf P') hvT' i j
    refine ⟨s, hs, ?_⟩
    have e1 : algebraMap (fixF E) E (((c * c : ℤ) : 𝓞 (fixF E)) : fixF E) = ((c * c : ℤ) : E) := by simp
    rw [← e1]
    exact h
  obtain ⟨hA, hB⟩ := local_step (vOf P') θ hδ c hc0 hcδ (Gm (vOf P')) (hGm (vOf P')) hcG
    (γ : Matrix (Fin n) (Fin n) E) hcg
  have hGu := hGm (vOf P')
  have hGG1 : Gm (vOf P') * star (Gm (vOf P')) = 1 := Matrix.mem_unitaryGroup_iff.mp hGu
  have hγ1 : (γ : Matrix (Fin n) (Fin n) E) * star (γ : Matrix (Fin n) (Fin n) E) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hγu
  have hGA : Gm (vOf P') * (star (Gm (vOf P')) * γ) = γ := by
    rw [← Matrix.mul_assoc, hGG1, Matrix.one_mul]
  have hγB : (γ : Matrix (Fin n) (Fin n) E) * (star (γ : Matrix (Fin n) (Fin n) E) * Gm (vOf P')) = Gm (vOf P') := by
    rw [← Matrix.mul_assoc, hγ1, Matrix.one_mul]
  have hGx : ∀ x, G hex.choose x = Gm (vOf P') *ᵥ x := fun x => by
    rw [hGmv, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe]
  have hv' : P.comap (phi E) = (vOf P').asIdeal := rfl
  rw [← hGQ]
  ext y
  simp only [PI.UG.gmap, Submodule.mem_map, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(star (Gm (vOf P')) * (γ : Matrix (Fin n) (Fin n) E)) *ᵥ x, mulVec_loc P hv' hA hx, ?_⟩
    rw [hGx, Matrix.mulVec_mulVec, hGA, toEquiv_apply]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(star (γ : Matrix (Fin n) (Fin n) E) * Gm (vOf P')) *ᵥ x, mulVec_loc P hv' hB hx, ?_⟩
    rw [toEquiv_apply, Matrix.mulVec_mulVec, hγB, hGx]
end Formalism.L2.KerInert
