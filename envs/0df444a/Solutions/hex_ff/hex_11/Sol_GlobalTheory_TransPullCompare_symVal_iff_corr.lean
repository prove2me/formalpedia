-- Prove2me | solution 1 for GlobalTheory.TransPullCompare.symVal_iff_corr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:39:11.809562+00:00
-- url     : https://prove2.me/submissions/b9a0e9f2-f294-4fdf-b7fc-7b9210dc0ab0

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
import Theorems.hex_97.hex_a9.Thm_GlobalTheory_TransPullCompare_id_left_eq
import Theorems.hex_66.hex_ed.Thm_GlobalTheory_TransPullCompare_lift_translT
import Theorems.hex_78.hex_5d.Thm_GlobalTheory_TransPullCompare_lift_negT
import Theorems.hex_1e.hex_d6.Thm_GlobalTheory_ThetaPullback_val_symGen
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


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
variable [GrpObj A] [IsCommMonObj A]
variable {L : LB A.left} {T : Over X} {k : ℤ}
namespace GlobalTheory.TransPullCompare
theorem _root_.solution (hL : L.IsLB) (θ : ThetaGrp A L k T) (ν : TwoGen L (snd T A ≫ ι[A]) k k) :
    LB.Gen.Corr L _ _ _ _ (symGen A L k θ ν) (LB.oneGen L) ↔ SymVal θ ν := by
  constructor
  · intro H W t v z J hJ
    have k₀ := (ThetaPullback.val_symGen θ ν (lift t (v * (t ≫ θ.pt))).left hJ).symm.trans
      ((val_corr hJ H _).trans (val_one _))
    rw [lift_translT, lift_negT, GrpObj.comp_inv, mul_inv_cancel_right, ← _root_.mul_assoc] at k₀
    exact mul_inv_eq_one.1 k₀
  · intro H
    refine corr_of_val hL fun y J hJ => ?_
    have k₀ := H _ (fst T A) (snd T A * (fst T A ≫ θ.pt)⁻¹) y J hJ
    rw [inv_mul_cancel_right] at k₀
    rw [val_one, id_left_eq, ThetaPullback.val_symGen θ ν _ hJ, lift_translT, lift_negT, GrpObj.comp_inv,
      ← _root_.mul_assoc]
    exact mul_inv_eq_one.2 k₀
end GlobalTheory.TransPullCompare
