-- Prove2me | solution 1 for GlobalTheory.SemiRigid.affine_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:54:56.204175+00:00
-- url     : https://prove2.me/submissions/8847f07b-d9e3-4c3b-9956-09ed1a6927aa

import Mathlib
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_4f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveRestrictPointsOfEtaleOfHenselian
import Definitions.hex_61.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_OneTmulNeZeroOfDomain
import Definitions.hex_18.hex_65.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsNoetherianModelOfSmooth
import Definitions.hex_22.hex_46.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIsoAppTopOfIsAffine
import Definitions.hex_c9.hex_77.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_EqCompSectionOfSurjectiveAppTop
import Definitions.hex_7a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SurjectiveAppOfIsAbelianScheme
import Definitions.hex_ea.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExtOfForallQuotient
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GeometricallyConnectedOfIsPullbackOfSurjective
import Definitions.hex_ab.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GroupRingHomConstOfLaurent
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Theorems.hex_3c.hex_3c.Thm_GlobalTheory_SemiRigid_unit_eq_one
import Theorems.hex_cf.hex_96.Thm_GlobalTheory_SemiRigid_pull_sp
import Theorems.hex_94.hex_fe.Thm_GlobalTheory_SemiRigid_unitSec_left
import Theorems.hex_15.hex_93.Thm_GlobalTheory_SemiRigid_exists_const
import Theorems.hex_b3.hex_6e.Thm_GlobalTheory_GroupRingConst_powChar_apply
import Theorems.hex_ac.hex_cc.Thm_GlobalTheory_GroupRingConst_pt_single
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_ea.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_isUnit_chi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.GroupRingConst.powChar_apply
attribute [local simp] GlobalTheory.GroupRingConst.pt_single
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Semi.Rosenlicht
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SemiRigid
open SplitTorus
variable {S : Scheme.{0}}
variable {R : CommRingCat.{0}} (X : Type) [AddCommGroup X] (t : Spec R ⟶ S)
variable [Module.Free ℤ X] [Module.Finite ℤ X] [IsDomain R]
namespace GlobalTheory.SemiRigid
theorem _root_.solution {H B : Over S} [GrpObj H] [GrpObj B] [IsProper B.hom] {Y : Type}
    [AddCommGroup Y] (i : splitTorus S Y ⟶ H) (q : H ⟶ B) [IsMonHom i] [IsMonHom q]
    (hk : IsPullback i (toUnit _) q η[B]) (d : grpSpec X t ⟶ H) (h₁ : unitSec X t ≫ d = 1)
    {L : CommRingCat.{0}} [Nontrivial L] (ρ : R ⟶ L) {s : Spec (torusRing L X) ⟶ S}
    (hs : Spec.map (CommRingCat.ofHom (R := torusRing R X) (S := torusRing L X)
      (AddMonoidAlgebra.mapRingHom X ρ.hom)) ≫ (grpSpec X t).hom = s)
    (h₂ : sp _ hs ≫ d = 1) : d = 1 := by
  have hq : d ≫ q = toUnit _ ≫ η[B] := by
    obtain ⟨k, e⟩ := exists_const X t B (d ≫ q)
    have h : unitSec X t ≫ d ≫ q = 1 := by rw [reassoc_of% h₁, MonObj.one_comp]
    have h' := congrArg (·.left) h
    simp only [Over.comp_left _ _ _ (unitSec X t), e, reassoc_of% (unitSec_left X t)] at h'
    apply Over.OverMorphism.ext
    rw [e, h', Hom.one_def, Over.comp_left, Over.comp_left, ← Category.assoc]
    rfl
  have : Mono i := hk.flip.mono_snd_of_mono
  obtain ⟨d', rfl⟩ : ∃ d', d' ≫ i = d := ⟨hk.lift d _ hq, hk.lift_fst _ _ _⟩
  have e₁ : unitSec X t ≫ d' = 1 := by
    rw [← cancel_mono i, Category.assoc, h₁, MonObj.one_comp]
  have e₂ : sp _ hs ≫ d' = 1 := by
    rw [← cancel_mono i, Category.assoc, h₂, MonObj.one_comp]
  have : d' = 1 := pull_ext fun a ↦ by
    rw [pull_one_chi]
    refine unit_eq_one ρ.hom ((isUnit_chi Y a).map _) ?_ ?_
    · exact (pull_sp _ _ d' _).symm.trans
        ((congrArg (pull · (chi Y a)) e₁).trans (pull_one_chi a))
    · exact (pull_sp _ _ d' _).symm.trans
        ((congrArg (pull · (chi Y a)) e₂).trans (pull_one_chi a))
  rw [this, MonObj.one_comp]
end GlobalTheory.SemiRigid
