-- Prove2me | solution 1 for GlobalTheory.UT.PullDescent.aV_even
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:29:17.152483+00:00
-- url     : https://prove2.me/submissions/d0e22943-bdae-4a77-9e36-a0bd6f6d2bea

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_08.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqTopOfThick
import Definitions.hex_76.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_DescentPowerIsoEndomorphismAbelianPartUniformiza
import Theorems.hex_86.hex_1b.Thm_GlobalTheory_UT_PullDescent_gen_even
import Theorems.hex_90.hex_5b.Thm_GlobalTheory_UT_PullDescent_map_fstG
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_7d.hex_d3.Thm_GlobalTheory_EvenPull_inv_fst
import Theorems.hex_e7.hex_e6.Thm_GlobalTheory_EvenPull_inv_left_comp
import Theorems.hex_bb.hex_ff.Thm_GlobalTheory_TorusInvariance_even_val
import Theorems.hex_15.hex_a8.Thm_GlobalTheory_UU_inv_left_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.PullDescent
open TorusInvariance WCub
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G] (U : UnifPre I D A G) {K : Type} [Fintype K] {ε : K → ℤ}
variable (a : K → (G ⟶ G)) [∀ k, IsMonHom (a k)] (β : LB.Gen (LB.LinComb U.LG.L (fun k => (a k).left) ε))
  (hβ : β.IsGen) (nβ : ∀ y J, Good U.LG.L y J → val β (eSec G) y J = 1)
include hβ nβ
omit hβ nβ
include hβ nβ
namespace GlobalTheory.UT.PullDescent
theorem _root_.solution (hG : GlobalFnsSt) (e : ℕ) {Z : Scheme.{0}} (r : Z ⟶ (thickObj R I e G).left) {z : Z} {J} {N}
    (hJ : Good D.toPre.P.L z J) (hN : Good U.LG.L z N) :
    aV U a β e z J N (r ≫ (ι[thickObj R I e G]).left) = aV U a β e z J N r *
      ∏ k, val D.toPre.sym ((r ≫ ((Over.pullback (thick R I e)).map (a k)).left) ≫ (U.gt e).pG.left) z J ^ ε k := by
  have iF : (ι[thickObj R I e G]).left ≫ (fstG I e G).left = (fstG I e G).left ≫ (ι[G]).left :=
    EvenPull.inv_fst _ G
  have e₁ : (r ≫ (ι[thickObj R I e G]).left) ≫ (fstG I e G).left = (r ≫ (fstG I e G).left) ≫ (ι[G]).left :=
    (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) iF).trans (Category.assoc _ _ _).symm)
  rw [aV, aV, e₁, gen_even U a β hβ nβ hG _ _ z N hN, _root_.mul_assoc, _root_.mul_assoc, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun k _ => ?_)
  rw [← mul_zpow, ← mul_zpow]
  refine congrArg (· ^ ε k) ?_
  have e₂ : (r ≫ (ι[thickObj R I e G]).left) ≫ ((Over.pullback (thick R I e)).map (a k)).left =
      (r ≫ ((Over.pullback (thick R I e)).map (a k)).left) ≫ (ι[thickObj R I e G]).left :=
    (Category.assoc _ _ _).trans ((congrArg (r ≫ ·)
      (EvenPull.inv_left_comp ((Over.pullback (thick R I e)).map (a k)))).trans (Category.assoc _ _ _).symm)
  have e₃ : (r ≫ (fstG I e G).left) ≫ (a k).left =
      (r ≫ ((Over.pullback (thick R I e)).map (a k)).left) ≫ (fstG I e G).left :=
    (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) (map_fstG e (a k)).symm).trans (Category.assoc _ _ _).symm)
  rw [e₂, e₃]
  exact (mul_comm _ _).trans ((even_val U _ hJ hN).symm.trans (mul_comm _ _))
end GlobalTheory.UT.PullDescent
