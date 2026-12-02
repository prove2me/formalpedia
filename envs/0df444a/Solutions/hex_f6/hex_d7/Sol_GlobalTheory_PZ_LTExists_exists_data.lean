-- Prove2me | solution 1 for GlobalTheory.PZ.LTExists.exists_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:43:22.550481+00:00
-- url     : https://prove2.me/submissions/455eccf7-bdec-4c9c-b302-9452b6613177

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LtSeries
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_2f.hex_ee.Def_GroundTheory_LocalFields_LubinTateUnramified
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_a9.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankInfMaximalUnramified
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_8c.hex_8a.Thm_GroundTheory_LocalField_Abstract_coe_conjHom
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_52.hex_33.Thm_GroundTheory_LocalField_Abstract_limitConj_mk
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_f1.hex_63.Thm_GroundTheory_LocalField_FormalGroup_aeval_ltPoly
import Theorems.hex_d2.hex_15.Thm_GroundTheory_LocalField_FormalGroup_ltPolyIter_succ
import Theorems.hex_b1.hex_71.Thm_GroundTheory_LocalField_FormalGroup_ltPolyIter_zero
import Theorems.hex_98.hex_9e.Thm_GroundTheory_LocalField_FormalGroup_ltPoly_monic
import Theorems.hex_0a.hex_73.Thm_GroundTheory_LocalField_FormalGroup_lubinTateLimitGalEquiv_apply
import Theorems.hex_72.hex_53.Thm_GroundTheory_LocalField_FormalGroup_lubinTate_smul_val
import Theorems.hex_0b.hex_9f.Thm_GroundTheory_LocalField_FormalGroup_mem_lubinTateTorsion_ltPoly_iff
import Theorems.hex_5d.hex_ed.Thm_GroundTheory_LocalField_FormalGroup_natDegree_ltPoly
import Theorems.hex_62.hex_d7.Thm_GroundTheory_LocalField_FormalGroup_subst_lubinTateHom
import Theorems.hex_f5.hex_8e.Thm_GroundTheory_LocalField_FormalGroup_valuation_lt_one_of_aeval_ltPolyIter_eq_zero
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_b2.hex_95.Thm_GroundTheory_LocalField_coe_conjUnits
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_d9.hex_5d.Thm_GroundTheory_LocalField_integerToCompleted_apply
import Theorems.hex_2f.hex_0e.Thm_GroundTheory_LocalField_localClassFieldData_deg
import Theorems.hex_45.hex_73.Thm_GroundTheory_LocalField_localClassFieldData_val
import Theorems.hex_04.hex_b8.Thm_GroundTheory_LocalField_localClassFieldTheory_deg
import Theorems.hex_83.hex_4a.Thm_GroundTheory_LocalField_localClassFieldTheory_val
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_86.hex_6a.Thm_GroundTheory_LocalField_rootEval_C
import Theorems.hex_82.hex_ae.Thm_GroundTheory_LocalField_rootEval_X
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_37.hex_e7.Thm_Reformulated_AutPerF_Acris_eval_surjective
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.Abstract.coe_conjHom
attribute [local simp] GroundTheory.LocalField.Abstract.cosetConj_mk
attribute [local simp] GroundTheory.LocalField.Abstract.limitConj_mk
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.coe_conjUnits
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.integerToCompleted_apply
attribute [local simp] GroundTheory.LocalField.localClassFieldData_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldData_val
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_val
attribute [local simp] GroundTheory.LocalField.maximalUnramifiedExtensionGaloisEquiv_apply
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.rootEval_C
attribute [local simp] GroundTheory.LocalField.rootEval_X
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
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
open ValuativeRel GroundTheory.LocalField GroundTheory.LocalField.FormalGroup IntermediateField
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.LTExists
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {Ω : Type} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra F Ω] [ValuativeExtension F Ω] [Algebra.IsAlgebraic F Ω]
namespace GlobalTheory.PZ.LTExists
theorem _root_.solution [IsAlgClosed Ω] [Normal F Ω] {π : 𝒪[F]} (hπ : Irreducible π) :
    ∃ (χ : (Ω ≃ₐ[F] Ω) →* 𝒪[F]ˣ) (z : ℕ → Ω), z 0 = 0 ∧ z 1 ≠ 0 ∧
      (∀ n, algebraMap F Ω (π : F) * z (n + 1) + z (n + 1) ^ Nat.card 𝓀[F] = z n) ∧
      ∀ g, ∃ φ : PowerSeries 𝒪[F], PowerSeries.constantCoeff φ = 0 ∧
        PowerSeries.coeff 1 φ = χ g ∧
        PowerSeries.C π * φ + φ ^ Nat.card 𝓀[F] =
          PowerSeries.subst (PowerSeries.C π * PowerSeries.X + PowerSeries.X ^ Nat.card 𝓀[F]) φ ∧
        ∀ n, HasSum (fun k => algebraMap F Ω ((PowerSeries.coeff k φ : 𝒪[F]) : F) * z n ^ k)
          (g (z n)) := by
  have hq := one_lt_card_residueField' F
  have hf := isLubinTateSeries_ltPoly π
  set p := (ltPoly π).map (algebraMap 𝒪[F] F) with hp

  have hsurj : ∀ y : Ω, ∃ x : Ω, Polynomial.aeval x p = y := by
    intro y
    have hd : (p.map (algebraMap F Ω)).natDegree ≠ 0 := by
      rw [hp, Polynomial.map_map, (ltPoly_monic π).natDegree_map, natDegree_ltPoly]
      omega
    obtain ⟨x, hx⟩ := IsAlgClosed.eval_surjective hd y
    exact ⟨x, (Polynomial.eval_map_algebraMap p x).symm.trans hx⟩
  choose r hr using hsurj
  have hπ0 : algebraMap F Ω (π : F) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap F Ω).injective]
    exact fun h => hπ.ne_zero (Subtype.ext h)
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (-algebraMap F Ω (π : F)) (n := Nat.card 𝓀[F] - 1) (by omega)
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), zero_eq_neg] at hw
    exact hπ0 hw
  let z : ℕ → Ω := fun n => Nat.casesOn n 0 fun m => r^[m] w
  have hz : ∀ n, Polynomial.aeval (z (n + 1)) p = z n := by
    rintro (_ | n)
    · show Polynomial.aeval w p = 0
      rw [hp, aeval_ltPoly, ← Nat.sub_add_cancel hq.le, pow_succ, hw]
      ring
    · show Polynomial.aeval (r^[n + 1] w) p = r^[n] w
      rw [Function.iterate_succ_apply', hr]
  have hiter : ∀ k n, Polynomial.aeval (z (n + k)) ((ltPolyIter π k).map (algebraMap 𝒪[F] F)) = z n := by
    intro k
    induction k with
    | zero => intro n; simp [ltPolyIter_zero]
    | succ k ih =>
      intro n
      rw [ltPolyIter_succ, Polynomial.map_comp, Polynomial.aeval_comp, ← hz n,
        show n + (k + 1) = n + 1 + k by ring, ih]
  have h0 : ∀ n, Polynomial.aeval (z n) ((ltPolyIter π n).map (algebraMap 𝒪[F] F)) = 0 := by
    intro n
    have h := hiter n 0
    rwa [zero_add] at h
  have hv : ∀ n, valuation Ω (z n) < 1 := fun n =>
    valuation_lt_one_of_aeval_ltPolyIter_eq_zero hπ n (h0 n)
  let e := lubinTateLimitGalEquiv (Ω := Ω) hπ hf
  refine ⟨e.symm.toMulEquiv.toMonoidHom.comp (AlgEquiv.restrictNormalHom (lubinTateLimit Ω hπ)), z, rfl, hw0,
    fun n => by rw [← hz n, hp, aeval_ltPoly], fun g => ?_⟩
  set u : 𝒪[F]ˣ := e.symm (AlgEquiv.restrictNormalHom (lubinTateLimit Ω hπ) g) with hu
  have hφ0 := (lubinTateHom hπ hf hf (u : 𝒪[F])).constantCoeff_eq_zero
  refine ⟨(lubinTateHom hπ hf hf (u : 𝒪[F])).toPowerSeries, hφ0, coeff_one_lubinTateHom hπ hf hf _, ?_, fun n => ?_⟩
  · have h := subst_lubinTateHom hπ hf hf (u : 𝒪[F])
    have hc : ((ltPoly π : Polynomial 𝒪[F]) : PowerSeries 𝒪[F]) =
        PowerSeries.C π * PowerSeries.X + PowerSeries.X ^ Nat.card 𝓀[F] := by
      simp [ltPoly]
    generalize (lubinTateHom hπ hf hf (u : 𝒪[F])).toPowerSeries = φ at h hφ0
    rw [hc] at h
    rw [← h]
    have hs : PowerSeries.HasSubst φ := PowerSeries.HasSubst.of_constantCoeff_zero' hφ0
    rw [← PowerSeries.coe_substAlgHom hs, map_add, map_mul, map_pow, PowerSeries.substAlgHom_X]
    congr 2
    exact ((PowerSeries.substAlgHom hs).commutes π).symm
  · let x : IdealPoint Ω (lubinTateFormalGroup hπ hf) := IdealPoint.mk (z n) (hv n)
    have hx : x ∈ lubinTateTorsion Ω hf n := (mem_lubinTateTorsion_ltPoly_iff n x).mpr (h0 n)
    have h1 := lubinTateLimitGalEquiv_apply hπ hf u hx
    have h2 : lubinTateLimitGalEquiv (Ω := Ω) hπ hf u = AlgEquiv.restrictNormalHom (lubinTateLimit Ω hπ) g :=
      e.apply_symm_apply _
    rw [h2, AlgEquiv.restrictNormalHom_apply, lubinTate_smul_val] at h1
    have h3 := hasSum_psEval' (lubinTateHom hπ hf hf (u : 𝒪[F])).toPowerSeries (fun _ : Unit => z n) fun _ => hv n
    change g (z n) = psEval _ (fun _ => z n) at h1
    rw [← (Finsupp.uniqueEquiv ()).symm.hasSum_iff, ← h1] at h3
    convert h3 using 1
    funext k
    simp [psTerm, PowerSeries.coeff, Finsupp.uniqueEquiv]
end GlobalTheory.PZ.LTExists
