-- Prove2me | solution 1 for GlobalTheory.TransPullCompare.Rel.isGen_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:32:55.722533+00:00
-- url     : https://prove2.me/submissions/a15e5b66-628a-4e46-a2eb-d654eba84e37

import Mathlib
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_a7.hex_47.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_EndomorphismPullbackRigid
import Definitions.hex_6c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaGrpPullback
import Definitions.hex_06.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalNormalisedMulByNatPullbackIso
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SpanEqTopOfFunctionals
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_14.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HasGenPull
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_f7.hex_32.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsTranslatedPullOfIsTransPull
import Theorems.hex_d2.hex_6e.Thm_GlobalTheory_TransPullCompare_mem_div_iff
import Theorems.hex_ba.hex_88.Thm_GlobalTheory_TransPullCompare_gm_div_two
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_46.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_of_gm
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (endT IsNormEnd)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PtTie GlobalTheory.IndefiniteRowSideFullHecke.EndomorphismPullbackRigid
open GlobalTheory GlobalTheory.TransPullCompare
variable {X : Scheme.{0}} {A : Over X}
variable {L : LB A.left} {T : Over X} {m f : T ⊗ A ⟶ A} {a b : ℤ}
namespace GlobalTheory.TransPullCompare
namespace Rel
theorem _root_.solution {α : TwoGen L m a b} {w : LB.Iso (PullPow L f b) (PowOver L a T)} (h : Rel α w) :
    α.IsGen ↔ w.IsGen := by
  obtain ⟨rfl, H⟩ := h
  constructor
  · rintro hα ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    obtain ⟨j, rfl, rfl⟩ : ∃ j : Fin 2 → L.ι, p₁ = (fun _ => j 0) ∧ p₂ = fun _ => j 1 :=
      ⟨![p₁ 0, p₂ 0], funext fun k => congrArg p₁ (Subsingleton.elim _ _),
        funext fun k => congrArg p₂ (Subsingleton.elim _ _)⟩
    obtain ⟨j', rfl, rfl⟩ : ∃ j : Fin 2 → L.ι, q₁ = (fun _ => j 0) ∧ q₂ = fun _ => j 1 :=
      ⟨![q₁ 0, q₂ 0], funext fun k => congrArg q₁ (Subsingleton.elim _ _),
        funext fun k => congrArg q₂ (Subsingleton.elim _ _)⟩
    refine unit_ext fun y hy => ?_
    have hj := (mem_div_iff j y).1 hy.1
    have hj' := (mem_div_iff j' y).1 hy.2
    refine ((gm_res _ y _ hy _).trans (H _ _ y j hj).symm).trans ((gen_trans hα _ y hj hj').trans ?_)
    exact ((map_mul _ _ _).trans (congrArg₂ (· * ·) (gm_div_two _ y j j' hj hj')
      ((gm_res _ y _ hy _).trans (H _ _ y j' hj').symm))).symm
  · intro hw
    refine isGen_of_gm _ fun y j j' hj hj' => ?_
    have hy : (𝟙 (T ⊗ A).left : _ ⟶ _) y ∈ (LB.div (PowOver L a T) (PullPow L m b)).U (fun _ => j 0, fun _ => j 1) ⊓
        (LB.div (PowOver L a T) (PullPow L m b)).U (fun _ => j' 0, fun _ => j' 1) :=
      ⟨(mem_div_iff j y).2 hj, (mem_div_iff j' y).2 hj'⟩
    refine (H _ _ y j hj).trans ((gm_res _ y _ hy _).symm.trans ((congrArg (gm _ y _) (hw _ _)).trans ?_))
    exact (map_mul _ _ _).trans (congrArg₂ (· * ·) (gm_div_two _ y j j' hj hj')
      ((gm_res _ y _ hy _).trans (H _ _ y j' hj').symm))
end Rel
end GlobalTheory.TransPullCompare
