-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.lker_crys
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T13:50:16.456029+00:00
-- url     : https://prove2.me/submissions/7d3fe9ed-6f60-405f-9d40-7d7605559197

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_20.hex_06.Thm_Formalism_MainNotions_LiftingTheory_lext_mem_Dcris
import Theorems.hex_dd.hex_56.Thm_Formalism_MainNotions_LiftingTheory_lext_funct
import Theorems.hex_20.hex_3e.Thm_Formalism_MainNotions_LiftingTheory_lext_fin
import Theorems.hex_25.hex_14.Thm_Formalism_MainNotions_LiftingTheory_lker_mapB_comp
import Theorems.hex_e5.hex_d4.Thm_Formalism_MainNotions_LiftingTheory_lker_mapB_id
import Theorems.hex_00.hex_6d.Thm_Formalism_MainNotions_LiftingTheory_lker_mapB_add
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable {V₀ V₁ V₂ : Type} [AddCommGroup V₀] [Module LL V₀] [Module Qp V₀] [IsScalarTower Qp LL V₀]
    [AddCommGroup V₁] [Module LL V₁] [Module Qp V₁] [IsScalarTower Qp LL V₁]
    [AddCommGroup V₂] [Module LL V₂] [Module Qp V₂] [IsScalarTower Qp LL V₂]
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution [FiniteDimensional LL V₀] [FiniteDimensional LL V₁] [FiniteDimensional LL V₂]
    (ρ₀ : Representation LL G V₀) (ρ₁ : Representation LL G V₁) (ρ₂ : Representation LL G V₂)
    (i : V₀ →ₗ[LL] V₁) (f : V₁ →ₗ[LL] V₂) (r : V₁ →ₗ[LL] V₀) (s : V₂ →ₗ[LL] V₁)
    (hri : r ∘ₗ i = LinearMap.id) (hsplit : i ∘ₗ r + s ∘ₗ f = LinearMap.id)
    (hfs : f ∘ₗ s = LinearMap.id) (hfi : f ∘ₗ i = 0)
    (hi : ∀ g x, i (ρ₀ g x) = ρ₁ g (i x)) (hf : ∀ g x, f (ρ₁ g x) = ρ₂ g (f x))
    (h1 : IsCrys PD ρ₁) (h2 : IsCrys PD ρ₂)
    (hF : Module.finrank LL ↥(Dcris PD ρ₀) ≤ Module.finrank Qp K₀ * Module.finrank LL V₀) :
    IsCrys PD ρ₀ := by
  have fin1 := lext_fin ρ₁ h1
  have fin2 := lext_fin ρ₂ h2
  have hiB : Function.Injective (lext_mapB (Qp := Qp) (B := B) i) := by
    intro a b hab
    have := congrArg (lext_mapB (Qp := Qp) (B := B) r) hab
    rwa [lker_mapB_comp, lker_mapB_comp, hri, lker_mapB_id, lker_mapB_id] at this

  let Φ₀ : ↥(Dcris PD ρ₀) →ₗ[LL] ↥(Dcris PD ρ₁) :=
    ((lext_mapB (Qp := Qp) (B := B) i).comp (Dcris PD ρ₀).subtype).codRestrict (Dcris PD ρ₁)
      (fun x => (lext_mem_Dcris ρ₁ _).2 (fun g => by
        change actVB PD ρ₁ g (lext_mapB i (x : V₀ ⊗[Qp] B)) = lext_mapB i (x : V₀ ⊗[Qp] B)
        rw [← lext_funct ρ₀ ρ₁ i hi, (lext_mem_Dcris ρ₀ _).1 x.2 g]))
  have hΦ₀ : Function.Injective Φ₀ := fun a b hab =>
    Subtype.ext (hiB (congrArg Subtype.val hab))
  have fin0 : Module.Finite LL ↥(Dcris PD ρ₀) := Module.Finite.of_injective Φ₀ hΦ₀

  let Φ : ↥(Dcris PD ρ₁) →ₗ[LL] ↥(Dcris PD ρ₂) :=
    ((lext_mapB (Qp := Qp) (B := B) f).comp (Dcris PD ρ₁).subtype).codRestrict (Dcris PD ρ₂)
      (fun x => (lext_mem_Dcris ρ₂ _).2 (fun g => by
        change actVB PD ρ₂ g (lext_mapB f (x : V₁ ⊗[Qp] B)) = lext_mapB f (x : V₁ ⊗[Qp] B)
        rw [← lext_funct ρ₁ ρ₂ f hf, (lext_mem_Dcris ρ₁ _).1 x.2 g]))

  have hback : ∀ x : V₁ ⊗[Qp] B, lext_mapB (Qp := Qp) (B := B) f x = 0 →
      lext_mapB i (lext_mapB r x) = x := by
    intro x hx
    have h := lker_mapB_id (Qp := Qp) (B := B) (LL := LL) x
    rw [← hsplit, lker_mapB_add, ← lker_mapB_comp, ← lker_mapB_comp, hx, map_zero, add_zero] at h
    exact h
  let Ψ : ↥(LinearMap.ker Φ) →ₗ[LL] ↥(Dcris PD ρ₀) :=
    ((lext_mapB (Qp := Qp) (B := B) r).comp
      ((Dcris PD ρ₁).subtype.comp (LinearMap.ker Φ).subtype)).codRestrict (Dcris PD ρ₀)
      (fun x => (lext_mem_Dcris ρ₀ _).2 (fun g => by
        have hx0 : lext_mapB (Qp := Qp) (B := B) f ((x : ↥(Dcris PD ρ₁)) : V₁ ⊗[Qp] B) = 0 :=
          congrArg Subtype.val (LinearMap.mem_ker.1 x.2)
        apply hiB
        change lext_mapB i (actVB PD ρ₀ g (lext_mapB r ((x : ↥(Dcris PD ρ₁)) : V₁ ⊗[Qp] B))) =
          lext_mapB i (lext_mapB r ((x : ↥(Dcris PD ρ₁)) : V₁ ⊗[Qp] B))
        rw [lext_funct ρ₀ ρ₁ i hi, hback _ hx0, (lext_mem_Dcris ρ₁ _).1 (x : ↥(Dcris PD ρ₁)).2 g]))
  have hΨ : Function.Injective Ψ := by
    intro a b hab
    have ha0 : lext_mapB (Qp := Qp) (B := B) f ((a : ↥(Dcris PD ρ₁)) : V₁ ⊗[Qp] B) = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.1 a.2)
    have hb0 : lext_mapB (Qp := Qp) (B := B) f ((b : ↥(Dcris PD ρ₁)) : V₁ ⊗[Qp] B) = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.1 b.2)
    have h : lext_mapB (Qp := Qp) (B := B) r ((a : ↥(Dcris PD ρ₁)) : V₁ ⊗[Qp] B) =
        lext_mapB r ((b : ↥(Dcris PD ρ₁)) : V₁ ⊗[Qp] B) := congrArg Subtype.val hab
    apply Subtype.ext
    apply Subtype.ext
    rw [← hback _ ha0, ← hback _ hb0, h]
  have e1 := LinearMap.finrank_range_add_finrank_ker Φ
  have e2 : Module.finrank LL ↥(LinearMap.range Φ) ≤ Module.finrank LL ↥(Dcris PD ρ₂) :=
    Submodule.finrank_le _
  have e3 : Module.finrank LL ↥(LinearMap.ker Φ) ≤ Module.finrank LL ↥(Dcris PD ρ₀) :=
    LinearMap.finrank_le_finrank_of_injective hΨ

  have hfsurj : Function.Surjective f := fun y => ⟨s y, LinearMap.congr_fun hfs y⟩
  have hiinj : Function.Injective i := fun a b hab => by
    have := congrArg r hab
    have h' : ∀ z, r (i z) = z := fun z => LinearMap.congr_fun hri z
    rwa [h', h'] at this
  have hker : LinearMap.ker f = LinearMap.range i := by
    ext x
    constructor
    · intro hx
      have := LinearMap.congr_fun hsplit x
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
        LinearMap.mem_ker.1 hx, map_zero, add_zero] at this
      exact ⟨r x, this⟩
    · rintro ⟨y, rfl⟩
      exact LinearMap.congr_fun hfi y
  have d1 := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.2 hfsurj, finrank_top, hker, LinearMap.finrank_range_of_inj hiinj] at d1
  unfold IsCrys at h1 h2 ⊢
  apply le_antisymm hF
  have : Module.finrank Qp K₀ * Module.finrank LL V₁ =
      Module.finrank Qp K₀ * Module.finrank LL V₂ + Module.finrank Qp K₀ * Module.finrank LL V₀ := by
    rw [← d1, mul_add]
  omega
end Formalism.MainNotions.LiftingTheory
