-- Prove2me | solution 1 for GlobalTheory.RatDuality.exists_eq_of_nondeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:27:48.024847+00:00
-- url     : https://prove2.me/submissions/b4404800-976c-4c8e-a94e-0cfbfa05b25f

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_46.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanOfLocalCohomologyShape
import Definitions.hex_3c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualLatFiniteFree
import Definitions.hex_55.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinIsoDualLatticeOfLocalTateDualityStatement
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralLocalDualityOfLocalTateDualityStatement
import Definitions.hex_7c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvIsoOfLocalTateDualityStatement
import Definitions.hex_57.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalLocalDualityOfLocalTateDuality
import Theorems.hex_09.hex_c4.Thm_GlobalTheory_RatDuality_frac_smul_eq_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_a3.Thm_GlobalTheory_LocDualInt_mk_qlift
import Theorems.hex_e1.hex_1c.Thm_GlobalTheory_LocDualInt_quotRep_mk
import Theorems.hex_47.hex_a5.Thm_GlobalTheory_LocDualInt_toZModRep_apply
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] GlobalTheory.LocDualInt.mk_qlift
attribute [local simp] GlobalTheory.LocDualInt.quotRep_mk
attribute [local simp] GlobalTheory.LocDualInt.toZModRep_apply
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
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.ChartRestriction.T2
noncomputable section
open GlobalTheory GlobalTheory.RatDuality
namespace GlobalTheory.RatDuality
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {A W : Type} [AddCommGroup A] [Module O A] [AddCommGroup W] [Module O W]
    (Φ : A →ₗ[O] W →ₗ[O] FractionRing O) (hA : ∀ c : O, c ≠ 0 → ∀ a : A, ∃ a', c • a' = a)
    (M : Submodule O W) (hM : M.FG) (hW : ∀ w : W, ∃ c : O, c ≠ 0 ∧ c • w ∈ M)
    (hnd : ∀ w, (∀ a, Φ a w = 0) → w = 0) (f : W →ₗ[O] FractionRing O) :
    ∃ a, ∀ w, Φ a w = f w := by
  classical
  haveI : Module.Finite O M := Module.Finite.iff_fg.2 hM
  haveI : Module.IsTorsionFree O M := ⟨fun r hr m₁ m₂ h => by
    have hr0 : r ≠ 0 := hr.ne_zero
    have h' : r • m₁ = r • m₂ := h
    have hw : ((m₁ - m₂ : M) : W) = 0 := hnd _ fun a => by
      have e : r • Φ a ((m₁ - m₂ : M) : W) = 0 := by
        rw [← map_smul, ← Submodule.coe_smul, smul_sub, h', sub_self, Submodule.coe_zero, map_zero]
      exact frac_smul_eq_zero hr0 e
    exact sub_eq_zero.1 (Subtype.ext hw)⟩
  obtain ⟨n, e⟩ := Module.basisOfFiniteTypeTorsionFree' (R := O) (M := M)
  let Ψ : A →ₗ[O] (Fin n → FractionRing O) := LinearMap.pi fun i => Φ.flip (e i : W)
  have hΨ : ∀ a i, Ψ a i = Φ a (e i : W) := fun _ _ => rfl

  let S : Submodule (FractionRing O) (Fin n → FractionRing O) :=
    { carrier := Set.range Ψ
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a + b, map_add Ψ a b⟩
      zero_mem' := ⟨0, map_zero Ψ⟩
      smul_mem' := by
        rintro c _ ⟨a, rfl⟩
        obtain ⟨⟨u, v⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors O) c
        obtain ⟨a', ha'⟩ := hA v (nonZeroDivisors.coe_ne_zero v) a
        refine ⟨u • a', ?_⟩
        rw [← ha', map_smul, map_smul, ← algebraMap_smul (FractionRing O) (v : O) (Ψ a'),
          smul_smul, IsLocalization.mk'_spec, algebraMap_smul] }
  have hS : S = ⊤ := by
    by_contra hne
    obtain ⟨lam, hlam0, hle⟩ := Submodule.exists_le_ker_of_lt_top S (lt_top_iff_ne_top.2 hne)
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors O) (Finset.univ : Finset (Fin n))
      (fun i => lam (fun j => if i = j then 1 else 0))
    choose μ hμ using fun i => hd i (Finset.mem_univ i)
    let w : M := ∑ i, μ i • e i
    have hw0 : (w : W) = 0 := hnd _ fun a => by
      have hker : lam (Ψ a) = 0 := hle ⟨a, rfl⟩
      rw [LinearMap.pi_apply_eq_sum_univ] at hker
      have : Φ a (w : W) = (d : O) • ∑ i, Ψ a i • lam (fun j => if i = j then 1 else 0) := by
        simp only [w, Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hΨ, smul_comm, smul_eq_mul, ← hμ i, Algebra.smul_def, mul_comm]
      rw [this, hker, smul_zero]
    have hμ0 : ∀ i, μ i = 0 := by
      have hw : w = 0 := Subtype.ext hw0
      have := (Fintype.linearIndependent_iff.1 e.linearIndependent) μ hw
      exact this
    apply hlam0
    refine LinearMap.pi_ext fun i x => ?_
    have hi : lam (fun j => if i = j then 1 else 0) = 0 := by
      have h1 := hμ i
      rw [hμ0 i, map_zero] at h1
      exact frac_smul_eq_zero (nonZeroDivisors.coe_ne_zero d) h1.symm
    have : (Pi.single i x : Fin n → FractionRing O) = x • (fun j => if i = j then 1 else 0) := by
      funext j
      by_cases h : i = j
      · subst h; simp
      · simp [h, Pi.single_apply, Ne.symm h]
    rw [this, map_smul, hi, smul_zero, LinearMap.zero_apply]
  obtain ⟨a, ha⟩ : (fun i => f (e i : W)) ∈ S := hS ▸ Submodule.mem_top
  refine ⟨a, fun w => ?_⟩
  have hM' : (Φ a).comp M.subtype = f.comp M.subtype :=
    e.ext fun i => by
      simp only [LinearMap.comp_apply, Submodule.subtype_apply]
      exact congrFun ha i
  obtain ⟨c, hc, hcw⟩ := hW w
  have h1 := LinearMap.congr_fun hM' ⟨c • w, hcw⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, map_smul] at h1
  have h2 : c • (Φ a w - f w) = 0 := by rw [smul_sub, h1, sub_self]
  exact sub_eq_zero.1 (frac_smul_eq_zero hc h2)
end GlobalTheory.RatDuality
