-- Prove2me | solution 1 for GlobalTheory.DRFil.exists_adapted_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:46:23.351652+00:00
-- url     : https://prove2.me/submissions/2db9d5da-77fe-44f5-a7f8-8e8f9b6d1730

import Mathlib
import Definitions.hex_bc.hex_e2.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DualExactSequence
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_97.hex_42.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AssociatedPowOfUnits
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_c8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsComponentEquiv
import Definitions.hex_79.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AntitoneFiltrationExistsAdaptedLinearIndepSet
import Definitions.hex_be.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndepOfLinearIndependentDdRE
import Definitions.hex_b8.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankMulLeFinrankDdROfSpans
import Definitions.hex_0f.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinBasisSubsetOfIsField
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanDOfFixed
import Definitions.hex_98.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComparisonIsFilteredStatement
import Definitions.hex_e9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConcretePeriodDeRhamModuleFinrankLeStatement
import Definitions.hex_e3.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveTensorBcrisToBdR
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_26.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdaptedOfSurjective
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_b6.hex_bd.Thm_GlobalTheory_DRFil_Adapted_fil_eq
import Theorems.hex_2c.hex_6f.Thm_GlobalTheory_DRFil_FildR_antitone
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_27.hex_d3.Thm_GlobalTheory_DRFil_eq_zero_of_forall_mem_FilV
import Theorems.hex_fa.hex_78.Thm_GlobalTheory_DRFil_exists_ext_mem_FilV
import Theorems.hex_8c.hex_d2.Thm_GlobalTheory_DRFil_ext_mem_FildR
import Theorems.hex_89.hex_da.Thm_GlobalTheory_DRFil_ext_mulR
import Theorems.hex_05.hex_25.Thm_GlobalTheory_DRFil_ext_sm
import Theorems.hex_b4.hex_de.Thm_GlobalTheory_DRFil_fil_antitone
import Theorems.hex_0b.hex_91.Thm_GlobalTheory_DRFil_indep_of_linearIndependent_DdRE
import Theorems.hex_db.hex_f4.Thm_GlobalTheory_DRFil_sm_comm
import Theorems.hex_31.hex_1c.Thm_GlobalTheory_DRFil_sm_idem_mem_DdRE
import Theorems.hex_95.hex_cb.Thm_GlobalTheory_DRFil_sm_idem_mem_FilV
import Theorems.hex_80.hex_83.Thm_GlobalTheory_DRFil_sm_one_tmul
import Theorems.hex_0c.hex_c8.Thm_GlobalTheory_DRFil_tmul_mem_FilV
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_4a.hex_ef.Thm_GlobalTheory_DeRhamCompare_tmul_mem_FilV
import Theorems.hex_f4.hex_e0.Thm_GlobalTheory_HasTriangularWeight_smul
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_d8.hex_e6.Thm_GlobalTheory_filtration_adapted_basis
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_37.hex_1e.Thm_Reformulated_AutPerF_BdR_fil_antitone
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.DRFil.actVdR_tmul
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DRFil
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Module
open scoped Formalism.Per
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B F : Type} [CommRing B] [CommRing F] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp F] [Algebra K₀ F] [Algebra K F] [IsScalarTower Qp K F]
    [IsScalarTower K₀ K F] [IsScalarTower Qp K₀ F]
    (PD : PeriodData G Qp K₀ K B F)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    {V' : Type} [AddCommGroup V'] [Module LL V'] [Module Qp V'] [IsScalarTower Qp LL V']
    {V'' : Type} [AddCommGroup V''] [Module LL V''] [Module Qp V''] [IsScalarTower Qp LL V'']
    [FiniteDimensional Qp K] [CharZero Qp] [FiniteDimensional Qp LL]
namespace GlobalTheory.DRFil
theorem _root_.solution (hF : IsField F) [FiniteDimensional LL V'] (ρ : Representation LL G V)
    (ρ' : Representation LL G V') [FiniteDimensional LL ↥(DdR PD ρ')] (g : V →ₗ[LL] V')
    (hg : ∀ σ v, g (ρ σ v) = ρ' σ (g v)) (hs : Function.Surjective g) (h : FilSpans PD ρ) (τ : K →ₐ[Qp] LL) :
    (∃ (m : ℕ) (d : Fin m → V' ⊗[Qp] F) (k : Fin m → ℤ), Adapted PD ρ' τ d k) ∧
      ∀ a, (FildR PD ρ τ a).map (ext Qp F g) = FildR PD ρ' τ a := by
  classical
  have hle : ∀ a, (FildR PD ρ τ a).map (ext Qp F g) ≤ FildR PD ρ' τ a := by
    rintro a _ ⟨x, hx, rfl⟩
    exact ext_mem_FildR PD ρ ρ' g hg τ hx
  obtain ⟨m, d, k, hli, hA⟩ := GlobalTheory.filtration_adapted_basis (fun a => (FildR PD ρ τ a).map (ext Qp F g))
    (fun a b hab => Submodule.map_mono (FildR_antitone PD ρ τ hab))
    (Submodule.finiteDimensional_of_le (S₂ := DdR PD ρ') (iSup_le fun a y hy => (hle a hy).1.1))
    (fun x hx => eq_zero_of_forall_mem_FilV PD (LL := LL) x fun a => (hle a (hx a)).2)
  have hmem : ∀ i, d i ∈ FildR PD ρ' τ (k i) := fun i =>
    hle _ ((hA (k i)).ge (Submodule.subset_span ⟨i, le_refl (k i), rfl⟩))
  have had : Adapted PD ρ' τ d k := by
    refine ⟨hmem, GlobalTheory.DRFil.indep_of_linearIndependent_DdRE PD ρ' τ d hF (fun i => (hmem i).1) hli, fun n y hy => ?_⟩
    let q : V' ⊗[Qp] F → Prop := fun y => ∃ r : Fin m → LL ⊗[Qp] F,
      (∀ i, r i ∈ FilV PD (LL := LL) (V := LL) (n - k i)) ∧ y = ∑ i, sm Qp F LL V' (r i) (d i)
    have q0 : q 0 := ⟨0, fun _ => Submodule.zero_mem _, by simp⟩
    have qa : ∀ x y, q x → q y → q (x + y) := by
      rintro x y ⟨r, hr, hx⟩ ⟨s, hs, hy⟩
      exact ⟨r + s, fun p => Submodule.add_mem _ (hr p) (hs p), by
        simp only [map_add, hx, hy, Pi.add_apply, LinearMap.add_apply, Finset.sum_add_distrib]⟩
    have qs : ∀ (c : LL) x, q x → q (c • x) := by
      rintro c x ⟨r, hr, hx⟩
      exact ⟨c • r, fun p => Submodule.smul_mem _ _ (hr p), by
        simp only [map_smul, hx, Pi.smul_apply, LinearMap.smul_apply, Finset.smul_sum]⟩
    have qm : ∀ (a : ℤ) (b : F), b ∈ PD.Fil (n - a) → ∀ x ∈ Submodule.span LL (d '' {i | a ≤ k i}),
        q (mulR Qp F LL V' b x) := by
      intro a b hb x hx
      induction hx using Submodule.span_induction with
      | zero => simpa using q0
      | add x y _ _ hx hy => rw [map_add]; exact qa _ _ hx hy
      | smul c x _ hx => rw [map_smul]; exact qs _ _ hx
      | mem x hx =>
        obtain ⟨i, hi, rfl⟩ := hx
        refine ⟨Pi.single i ((1 : LL) ⊗ₜ[Qp] b), fun j => ?_, ?_⟩
        · by_cases hj : j = i
          · subst hj
            rw [Pi.single_eq_same]
            exact tmul_mem_FilV PD _ (fil_antitone PD (sub_le_sub_left hi n) hb)
          · rw [Pi.single_eq_of_ne hj]
            exact Submodule.zero_mem _
        · rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp),
            Pi.single_eq_same, sm_one_tmul]
    obtain ⟨x, hx, rfl⟩ := exists_ext_mem_FilV PD g hs hy
    obtain ⟨m', k', b, e, he, rfl⟩ := h n x hx
    change q _
    rw [map_sum, map_sum]
    refine Finset.sum_induction _ q qa q0 fun i _ => ?_
    rw [ext_mulR, ← sm_one_tmul, sm_comm, sm_one_tmul, ← ext_sm]
    refine qm (k' i) (b i) (he i).2.2 _ ((hA (k' i)).le ⟨_, ⟨?_, ?_⟩, rfl⟩)
    · exact sm_idem_mem_DdRE PD ρ τ (he i).1
    · exact sm_idem_mem_FilV PD τ (he i).2.1
  exact ⟨⟨m, d, k, had⟩, fun a => (hA a).trans (had.fil_eq a).symm⟩
end GlobalTheory.DRFil
