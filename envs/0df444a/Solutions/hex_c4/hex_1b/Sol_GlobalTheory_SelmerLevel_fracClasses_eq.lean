-- Prove2me | solution 1 for GlobalTheory.SelmerLevel.fracClasses_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:41:56.051684+00:00
-- url     : https://prove2.me/submissions/7587d6c2-671c-40ed-a836-592362f0bb90

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_72.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompatibleCoboundaries
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SelmerLevel
variable {O O' : Type} [CommRing O] [IsDomain O] [CommRing O'] [IsDomain O'] [Algebra O O']
  [FaithfulSMul O O'] [Module.Finite O O'] {ι : Type} [Fintype ι] (b : Module.Basis ι O O')
attribute [local instance] FractionRing.liftAlgebra
open Formalism.MainNotions.BlochKatoReduction
namespace GlobalTheory.SelmerLevel
theorem _root_.solution {Γ O₀ : Type} [Group Γ] [TopologicalSpace Γ] [CommRing O₀] (φ : O₀ →+* O)
    (hφ : Function.Injective φ) {r : ℕ} (ρ : Representation O Γ (Fin r → KmodO O))
    (ρ' : Representation O' Γ (Fin r → KmodO O'))
    (he : ∀ a g m, (divComp b r).p a (ρ' g m) = ρ g ((divComp b r).p a m))
    (hu : ∃ a, IsUnit (b.repr 1 a)) {C : Type}
    (P : C → Prop) (Fr : C → Γ → Fin r → O₀ → O₀ → Prop) (hFr : ∀ c g a n d, Fr c g a n d → d ≠ 0) :
    fracClasses ((algebraMap O O').comp φ) ρ' P Fr =
      ((divComp b r).h1 he).inc '' fracClasses φ ρ P Fr := by
  ext x
  constructor
  · rintro ⟨z, c, y, hc, hy, hz, rfl⟩
    choose n d hF hy using hy
    have hd : ∀ g a, algebraMap O (FractionRing O) (φ (d g a)) ≠ 0 := fun g a => by
      simpa [map_eq_zero_iff φ hφ] using hFr _ _ _ _ _ (hF g a)
    let y₀ : Γ → Fin r → FractionRing O := fun g a =>
      algebraMap O (FractionRing O) (φ (n g a)) / algebraMap O (FractionRing O) (φ (d g a))
    have hy₀ : ∀ g a, algebraMap O (FractionRing O) (φ (d g a)) * y₀ g a =
        algebraMap O (FractionRing O) (φ (n g a)) := fun g a => mul_div_cancel₀ _ (hd g a)
    have hyy : ∀ g a, algebraMap (FractionRing O) (FractionRing O') (y₀ g a) = y g a := by
      intro g a
      have h1 := congrArg (algebraMap (FractionRing O) (FractionRing O')) (hy₀ g a)
      have h2 := hy g a
      simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply] at h2
      rw [IsScalarTower.algebraMap_apply O (FractionRing O) (FractionRing O'),
        IsScalarTower.algebraMap_apply O (FractionRing O) (FractionRing O')] at h2
      rw [map_mul, ← h2] at h1
      exact mul_left_cancel₀ ((map_ne_zero _).2 (hd g a)) h1
    let z₀ : Γ → Fin r → KmodO O := fun g a => Submodule.Quotient.mk (y₀ g a)
    have hzz : ((divComp b r).pi Γ).inc z₀ = z := by
      funext g a
      rw [hz, ← hyy]
      rfl
    have hz₀ : z₀ ∈ Z1 ρ := by
      obtain ⟨a, u, hu⟩ := hu
      have := ((divComp b r).compatible_cocycles he z).1 z.2 a
      rw [← hzz, Comp.p_inc', ← hu] at this
      simpa [smul_smul] using (Z1 ρ).smul_mem (↑u⁻¹ : O) this
    refine ⟨Submodule.Quotient.mk ⟨z₀, hz₀⟩, ⟨⟨z₀, hz₀⟩, c, y₀, hc, fun g a => ⟨_, _, hF g a, hy₀ g a⟩,
      fun _ _ => rfl, rfl⟩, ?_⟩
    exact congrArg Submodule.Quotient.mk (Subtype.ext hzz)
  · rintro ⟨_, ⟨z, c, y, hc, hy, hz, rfl⟩, rfl⟩
    refine ⟨((divComp b r).compatible_cocycles he).sub.inc z, c,
      fun g a => algebraMap (FractionRing O) (FractionRing O') (y g a), hc, fun g a => ?_,
      fun g a => ?_, rfl⟩
    · obtain ⟨n, d, hF, hy⟩ := hy g a
      refine ⟨n, d, hF, ?_⟩
      have h1 := congrArg (algebraMap (FractionRing O) (FractionRing O')) hy
      simpa [← IsScalarTower.algebraMap_apply] using h1
    · change (frac_compat b).quot.inc (z.1 g a) = _
      rw [hz]
      rfl
end GlobalTheory.SelmerLevel
