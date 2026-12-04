-- Prove2me | solution 1 for GlobalTheory.DefiniteOps.single_mem_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:14:03.215951+00:00
-- url     : https://prove2.me/submissions/86403270-47b6-48fc-b6ae-7fe33b60e8c8

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_38.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsDCOfMemDoubleCoset
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicInnerDoubleCosetOpAdjoint
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_2e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ReprMemOfBasisRational
import Definitions.hex_a3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DcOpCommOfCommute
import Definitions.hex_e8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivisorsAtInvDualLabelAndStabilizerMul
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalLabelOperatorsOnHyperspecialFixedVectorStatement
import Definitions.hex_39.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalHeckeCombinationsCommuteFixedVectorsStatement
import Definitions.hex_3e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalHeckeConjPlaceEqDualLabelStatement
import Definitions.hex_65.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealizationFamilyNormalOperators
import Theorems.hex_0b.hex_0a.Thm_GlobalTheory_DefiniteOps_isDC_image
import Theorems.hex_f1.hex_0e.Thm_GlobalTheory_DefiniteOps_dcOp_image
import Theorems.hex_7e.hex_cf.Thm_GlobalTheory_DefiniteOps_dcOp_mem
import Theorems.hex_a3.hex_46.Thm_GlobalTheory_DefiniteOps_zero_mem_adj
import Theorems.hex_54.hex_42.Thm_GlobalTheory_DefiniteOps_mem_adj_congr
import Theorems.hex_14.hex_87.Thm_GlobalTheory_DefiniteOps_rep_spec
import Theorems.hex_84.hex_76.Thm_GlobalTheory_DefiniteOps_opOf_nonlab
import Theorems.hex_ea.hex_cd.Thm_GlobalTheory_DefiniteOps_supp_of_sphOp
import Theorems.hex_bf.hex_29.Thm_GlobalTheory_DefiniteOps_supp_rep
import Theorems.hex_c2.hex_9c.Thm_GlobalTheory_DefiniteOps_mem_hyp
import Theorems.hex_d4.hex_ca.Thm_GlobalTheory_DefiniteOps_exists_sphOp_pair
import Theorems.hex_1c.hex_45.Thm_GlobalTheory_DefiniteOps_local_level
import Theorems.hex_a6.hex_6c.Thm_GlobalTheory_DefiniteOps_fixed_of_mem
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_45.hex_9e.Thm_GlobalTheory_HkB_LocSplit_dcOp_mem
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_54.hex_d5.Thm_GlobalTheory_IdemSupport_supported_group_and_prime_idempotents
import Theorems.hex_be.hex_3b.Thm_GlobalTheory_SplitHeckeAdj_fin_inj
import Theorems.hex_58.hex_0b.Thm_GlobalTheory_SplitHeckeAdj_norm_chi
import Theorems.hex_6d.hex_53.Thm_GlobalTheory_T_spherical_label_operators_on_hyperspecial_fixed_vectors
import Theorems.hex_51.hex_08.Thm_GlobalTheory_adInner_dcOp_adjoint


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DefiniteOps
open GlobalTheory.SplitHeckeAdj GlobalTheory.IdemSupport
variable {D : D7}
variable (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E))
  (L : LevDat D.host.E ℂ V.rank) (hβ : IsBaseFrame V β Λ 1) (P : Pl D.host.E)
  (hoff : ∀ PP, PP ∈ L.Pg ∨ PP ∈ L.Q → PP ≠ P ∧ ¬ Formalism.IndefR.Lev.IsConjPl PP P)
include hβ hoff
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] (ρ : GQ V →* Module.End ℂ W)
namespace GlobalTheory.DefiniteOps
theorem _root_.solution (hρ : ∀ γ u u', inner ℂ (ρ γ u) (ρ γ u') = inner ℂ u u') {I : Type} [Fintype I] (y : I → Bridge.Gf V)
    (hy : Bridge.IsReps (Bridge.ratF V) (levEnv V β L).J y)
    (hfin : ∀ i, Finite (Bridge.stab (Bridge.ratF V) (levEnv V β L).J (y i))) (d : List ℤ)
    (F : Bridge.Gf V → W) (hF : F ∈ Bridge.AdForms (Bridge.ratF V) ρ (levEnv V β L).J (levEnv V β L).χ) :
    opOf (rtr (fin V) W) P (Finsupp.single d 1) F ∈ Bridge.AdForms (Bridge.ratF V) ρ (levEnv V β L).J (levEnv V β L).χ ∧
      ∀ F' ∈ Bridge.AdForms (Bridge.ratF V) ρ (levEnv V β L).J (levEnv V β L).χ,
        Bridge.adInner (Bridge.ratF V) (levEnv V β L).J y (opOf (rtr (fin V) W) P (Finsupp.single d 1) F) F' =
          Bridge.adInner (Bridge.ratF V) (levEnv V β L).J y F (opOf (rtr (fin V) W) P (Finsupp.single (dualLab d) 1) F') := by
  classical
  by_cases hd : IsLab V P d
  swap
  · have hd' : ¬ IsLab V P (dualLab d) := fun h => hd (((GlobalTheory.T.spherical_label_operators_on_hyperspecial_fixed_vectors V P).2.2.2.1 d).1.2 h)
    exact zero_mem_adj _ _ y _ _ _ (opOf_nonlab _ hd) (opOf_nonlab _ hd') F
  refine ((supported_group_and_prime_idempotents V).2.1 P).elim fun e he => he.elim fun f hP => ?_
  have h0 := local_level V β Λ L hβ P hoff hP
  have h1 := h0.1
  have h2 := h0.2.1
  have h3 := h0.2.2
  have hN := ((supported_group_and_prime_idempotents V).2.2.1 P e f hP).2.2.1
  refine (exists_sphOp_pair hP (suppGroup V f ⊓ (levEnv V β L).J.comap (fin V))
    (fun g => (mem_hyp hP g).trans (h3 g)) hd).elim fun α hα => hα.elim fun R' a0 => ?_
  have a1 := a0.1
  have a2 := a0.2.1
  have a3 := a0.2.2.1
  have a4 := a0.2.2.2
  have s1 := supp_rep (V := V) d hP
  have s2 := supp_of_sphOp hP a3
  have d1 := isDC_image (fin V) _ (suppGroup V f) _ h3 h1 α a1 _ s1 (fun γ hγ => (a2.1 γ hγ).2) a2.2
  have d2 := isDC_image (fin V) _ (suppGroup V f) _ h3 h1 α⁻¹ ((suppGroup V f).inv_mem a1) _ s2
    (fun γ hγ => (a4.1 γ hγ).2) a4.2
  rw [MonoidHom.map_inv] at d2
  have m : ∀ R : Finset (GA D V), (∀ γ ∈ R, SuppF V f γ) → ∀ a ∈ R.image (fin V), a ∈ (suppGroup V f).map (fin V) := by
    intro R hR a ha
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨γ, hR γ hγ, rfl⟩
  have i : ∀ R : Finset (GA D V), (∀ γ ∈ R, SuppF V f γ) → ∀ g ∈ R, ∀ g' ∈ R, fin V g = fin V g' → g = g' :=
    fun R hR g hg g' hg' => fin_inj V (hN _ (hR g hg)) (hN _ (hR g' hg'))
  have e1 : opOf (rtr (fin V) W) P (Finsupp.single d 1) F = Bridge.dcOp ((Hk3.rep V P d).image (fin V)) F :=
    (((GlobalTheory.T.spherical_label_operators_on_hyperspecial_fixed_vectors V P).1 _ _ (rep_spec hd)).2 _ _ F (fixed_of_mem V β Λ L hβ P hoff ρ F hF)).symm.trans
      (dcOp_image _ _ (i _ s1) F).symm
  have e2 : ∀ F' ∈ Bridge.AdForms (Bridge.ratF V) ρ (levEnv V β L).J (levEnv V β L).χ,
      opOf (rtr (fin V) W) P (Finsupp.single (dualLab d) 1) F' = Bridge.dcOp (R'.image (fin V)) F' := fun F' hF' =>
    (((GlobalTheory.T.spherical_label_operators_on_hyperspecial_fixed_vectors V P).1 _ R' a3).2 _ _ F' (fixed_of_mem V β Λ L hβ P hoff ρ F' hF')).symm.trans
      (dcOp_image _ _ (i _ s2) F').symm
  exact mem_adj_congr (· ∈ Bridge.AdForms (Bridge.ratF V) ρ (levEnv V β L).J (levEnv V β L).χ)
    (Bridge.adInner (Bridge.ratF V) (levEnv V β L).J y) e1 e2 (dcOp_mem _ ρ _ _ _ _ _ h1 h2 (m _ s1) d1 F hF)
    (GlobalTheory.adInner_dcOp_adjoint (Bridge.ratF V) ρ _ _ _ y _ _ _ hρ (norm_chi V β Λ L hβ) hy hfin h1 h2 (m _ s1) (m _ s2)
      d1 d2 F hF)
end GlobalTheory.DefiniteOps
