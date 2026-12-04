-- Prove2me | solution 1 for GlobalTheory.KTrivSpread.trivAlong_dvr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:12:50.924482+00:00
-- url     : https://prove2.me/submissions/9d4caa6b-9df8-4035-977e-50c88a11afec

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_a9.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAwaySurjective
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleIffVeryAmpleBy
import Definitions.hex_12.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_InKIffTrivialTwist
import Definitions.hex_b4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfQuasiAffine
import Definitions.hex_99.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsClosedSubschemeTranslationKernel
import Definitions.hex_7e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KTrivOfGeneric
import Definitions.hex_f2.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KTrivOfKTrivNonemptyOpenNormalCharZero
import Theorems.hex_ff.hex_8b.Thm_GlobalTheory_KTrivSpread_trivAlong_of_kTriv
import Theorems.hex_14.hex_7f.Thm_GlobalTheory_KTrivSpread_relAmple_chart
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_49.hex_7b.Thm_GlobalTheory_KTrivGeneric_kTriv_of_generic
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_65.hex_73.Thm_GlobalTheory_Published_KernelFiniteFlatSt_kTriv_of_generic
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull
import Theorems.hex_3b.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_isAb_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.AbLaw GlobalTheory.UU
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.KTrivSpread
variable {S S' : Scheme.{0}} {f : S' ⟶ S} {A : Over S} {A' : Over S'} [GrpObj A] [GrpObj A'] {φ : A'.left ⟶ A.left}
  {L : LB A.left}
variable [IsCommMonObj A] {R : Type} [CommRing R]
namespace GlobalTheory.KTrivSpread
theorem _root_.solution (hG : GlobalFnsSt) (j : Sp R ⟶ S) [IsOpenImmersion j] (hA : IsAbelianScheme A) (M : RigLB A)
    (c : CubicalStr A M) (ha : RelAmple A M.L) (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CharZero V] (g : Sp V ⟶ Sp R)
    (h : TrivAlong A M.L ((TF (R := V) (AlgebraicClosure (FractionRing V))).hom ≫ g ≫ j)) :
    TrivAlong A M.L (g ≫ j) := by
  have hp := isGrpPullback_pullback A (g ≫ j)
  obtain ⟨hL, hr, ⟨c', -⟩, -⟩ := CubePf.cubePull S _ A _ (cubeMapOf hp) M c
  refine trivAlong_of_kTriv hp M.isLB (GlobalTheory.KTrivGeneric.kTriv_of_generic hG V _ (TLinPf.isAb_pullback _ A hA)
    ((cubeMapOf hp).rigLB M hL hr) c' (relAmple_chart j g M.isLB ha) fun x hx => ?_)
  exact h.pull hp M.isLB _ (𝟙 _) (Category.id_comp _) x hx
end GlobalTheory.KTrivSpread
