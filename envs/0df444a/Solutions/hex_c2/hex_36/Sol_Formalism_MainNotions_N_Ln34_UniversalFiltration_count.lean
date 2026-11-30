-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.UniversalFiltration.count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:40:16.343557+00:00
-- url     : https://prove2.me/submissions/8f689658-f96f-45f9-9f62-ded71cf3bc00

import Definitions.hex_8e.hex_7e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LatticeFinrank
import Definitions.hex_7f.hex_a6.Def_Formalism_SharpRestriction_LevelLetterCocycles_DdRFull
import Definitions.hex_c0.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UniversalFiltrationHolds
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ab.hex_93.Thm_Formalism_MainNotions_N_Ln34_UniversalFiltration_fr_fildR_anti
import Theorems.hex_60.hex_ed.Thm_Formalism_MainNotions_N_Ln34_UniversalFiltration_fr_fildR_hi
import Theorems.hex_b5.hex_8c.Thm_Formalism_MainNotions_N_Ln34_UniversalFiltration_fr_fildR_lo
import Theorems.hex_ee.hex_73.Thm_Formalism_MainNotions_N_Ln34_UniversalFiltration_fr_multV_of_not_jump
import Theorems.hex_85.hex_bb.Thm_Formalism_MainNotions_N_Ln34_UniversalFiltration_fr_sum_multV
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe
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
set_option synthInstance.maxHeartbeats 400000
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UniversalFiltration
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules PowerSeries
open scoped TensorProduct
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)
namespace Formalism.MainNotions.N.Ln34.UniversalFiltration
theorem _root_.solution (τ : K →ₐ[Qp] LL) [FiniteDimensional LL ↥(DdRE PD ρ τ)] {r : ℕ}
    (Phi : (Fin r → LL) →ₗ[LL] V ⊗[Qp] BdR) (hinj : Function.Injective Phi)
    (Oth : Submodule LL (V ⊗[Qp] BdR)) (hIO : Disjoint (LinearMap.range Phi) Oth)
    (hcomap : ∀ a : ℤ, finrank LL ↥((FildR PD ρ τ a ⊔ Oth).comap Phi) = finrank LL ↥(FildR PD ρ τ a))
    (hdR' : finrank LL ↥(DdRE PD ρ τ) = r) (FC : ℤ → Submodule LL (V ⊗[Qp] BdR))
    (hFC : ∀ a, FC a = FildR PD ρ τ a ⊔ Oth)
    (S η m : ℕ) (upτ : Bool) (bτ : ℕ)
    (hj : JumpsInV PD ρ τ (deep upτ bτ S ∪ Set.Icc (-(η : ℤ)) η)) (hηb : η < bτ)
    (hm : ∑ a ∈ Finset.Icc (-(η : ℤ)) η, multV PD ρ τ a ≤ m) :
    (upτ = true →
      (∀ i : ℤ, i < -((bτ : ℤ) + S) → ∀ d : Fin r → LL, Phi d ∈ FC (-i) → d = 0) ∧
      r ≤ finrank LL ↥((FC bτ).comap Phi) + m) ∧
    (upτ = false → finrank LL ↥((FC (-(bτ : ℤ) + 1)).comap Phi) ≤ m) := by
  classical
  have : ∀ a, FiniteDimensional LL ↥(FildR PD ρ τ a) :=
    fun a => Submodule.finiteDimensional_of_le (inf_le_left : FildR PD ρ τ a ≤ DdRE PD ρ τ)
  obtain ⟨hi, hhi⟩ := fr_fildR_hi PD ρ τ
  obtain ⟨lo, hlo⟩ := fr_fildR_lo PD ρ τ
  have hmult0 : ∀ a, a ∉ deep upτ bτ S → a ∉ Set.Icc (-(η : ℤ)) η → multV PD ρ τ a = 0 :=
    fun a h1 h2 => fr_multV_of_not_jump PD ρ τ a (fun hJ => (hj a hJ).elim h1 h2)
  refine ⟨fun hup => ⟨?_, ?_⟩, fun hdn => ?_⟩
  · intro i hi' d hd
    rw [hFC] at hd
    have htop : FildR PD ρ τ ((bτ : ℤ) + S + 1) = ⊥ := by
      have hsum := fr_sum_multV PD ρ τ ((bτ : ℤ) + S + 1) (max hi ((bτ : ℤ) + S + 1)) (le_max_right _ _)
      have h0 : ∑ a ∈ Finset.Ico ((bτ : ℤ) + S + 1) (max hi ((bτ : ℤ) + S + 1)), multV PD ρ τ a = 0 :=
        Finset.sum_eq_zero fun a ha => by
          rw [Finset.mem_Ico] at ha
          refine hmult0 a (fun h => ?_) (fun h => ?_)
          · rw [hup] at h
            simp only [deep, if_true, Set.mem_Icc] at h
            omega
          · rw [Set.mem_Icc] at h
            omega
      rw [hhi _ (le_max_left _ _), finrank_bot, h0] at hsum
      exact Submodule.finrank_eq_zero.1 (by omega)
    have h1 : FildR PD ρ τ (-i) ⊔ Oth ≤ Oth :=
      sup_le (le_trans (fr_fildR_anti PD ρ τ (by omega)) (htop ▸ bot_le)) le_rfl
    have h0 := Submodule.disjoint_def.1 hIO _ ⟨d, rfl⟩ (h1 hd)
    exact hinj (by rw [h0, map_zero])
  · rw [hFC, hcomap]
    have hsum := fr_sum_multV PD ρ τ (min lo (-(η : ℤ))) bτ (by omega)
    have hsub : ∑ a ∈ Finset.Icc (-(η : ℤ)) η, multV PD ρ τ a =
        ∑ a ∈ Finset.Ico (min lo (-(η : ℤ))) bτ, multV PD ρ τ a := by
      refine Finset.sum_subset (fun a ha => ?_) (fun a ha hna => hmult0 a (fun h => ?_) (fun h => ?_))
      · rw [Finset.mem_Icc] at ha
        rw [Finset.mem_Ico]
        omega
      · rw [hup] at h
        simp only [deep, if_true, Set.mem_Icc] at h
        rw [Finset.mem_Ico] at ha
        omega
      · exact hna (by rw [Finset.mem_Icc]; exact h)
    rw [hlo _ (min_le_left _ _), hdR'] at hsum
    omega
  · rw [hFC, hcomap]
    have hsum := fr_sum_multV PD ρ τ (-(bτ : ℤ) + 1) (max hi ((η : ℤ) + 1)) (by omega)
    have hsub : ∑ a ∈ Finset.Icc (-(η : ℤ)) η, multV PD ρ τ a =
        ∑ a ∈ Finset.Ico (-(bτ : ℤ) + 1) (max hi ((η : ℤ) + 1)), multV PD ρ τ a := by
      refine Finset.sum_subset (fun a ha => ?_) (fun a ha hna => hmult0 a (fun h => ?_) (fun h => ?_))
      · rw [Finset.mem_Icc] at ha
        rw [Finset.mem_Ico]
        omega
      · rw [hdn] at h
        simp only [deep, Bool.false_eq_true, if_false, Set.mem_Icc] at h
        rw [Finset.mem_Ico] at ha
        omega
      · exact hna (by rw [Finset.mem_Icc]; exact h)
    rw [hhi _ (le_max_left _ _), finrank_bot] at hsum
    omega
end Formalism.MainNotions.N.Ln34.UniversalFiltration
