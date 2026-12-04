-- Prove2me | solution 1 for GlobalTheory.BiextTriv.exists_gen_of_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:48:13.530188+00:00
-- url     : https://prove2.me/submissions/11b50614-3045-42de-98b1-5a9eed67cf4d

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_5f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_BijectiveToPushforwardComp
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_f3.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UniqueFactorizationMonoidAddMonoidAlgebraOfFree
import Definitions.hex_6d.hex_da.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueCharacterOfMul
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_35.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGrpObjSplitExtensionOfGenerators
import Definitions.hex_5a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceOfSection
import Definitions.hex_51.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNormalisedGen
import Theorems.hex_eb.hex_7a.Thm_GlobalTheory_LB_exists_isFrame_iff_free
import Theorems.hex_47.hex_58.Thm_GlobalTheory_LB_exists_isGen_iff_isFrame
import Theorems.hex_42.hex_64.Thm_GlobalTheory_LB_invertible_sections
import Theorems.hex_b1.hex_8a.Thm_GlobalTheory_QCoh_isBaseChange_pullbackSections
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.BiextTriv
open GlobalTheory.GeneratorLaw GlobalTheory.TorusUnit
namespace GlobalTheory.BiextTriv
theorem _root_.solution {B E : Scheme.{0}} [IsAffine B] [IsAffine E] (e : B ⟶ E)
    (hinj : Function.Injective (CommRing.Pic.mapRingHom (e.appLE ⊤ ⊤ le_top).hom)) {N : LB E} (hN : N.IsLB)
    (h : ∃ t : LB.Gen (N.pull e), t.IsGen) : ∃ t : LB.Gen N, t.IsGen := by
  have hq := GlobalTheory.LB.isQuasicoherent_toMod hN
  have i1 := GlobalTheory.LB.invertible_sections hN (isAffineOpen_top E)
  have f1 := (GlobalTheory.LB.exists_isFrame_iff_free (pull_isLB hN e) (isAffineOpen_top B)).1
    ((GlobalTheory.LB.exists_isGen_iff_isFrame (pull_isLB hN e)).1 h)
  have f2 : Module.Free Γ(B, ⊤) Γ((Scheme.Modules.pullback e).obj (GlobalTheory.LB.toMod N), ⊤) :=
    Module.Free.of_equiv (GlobalTheory.LB.appLinearEquiv (GlobalTheory.LB.pullbackIso hN e) ⊤).symm
  have bc := QCoh.isBaseChange_pullbackSections e (GlobalTheory.LB.toMod N) (isAffineOpen_top B) (isAffineOpen_top E) le_top
  have hle : (⊤ : B.Opens) ≤ e ⁻¹ᵁ ⊤ := le_top
  letI := QCoh.appLEAlgebra e hle
  letI := QCoh.appLEModule e ((Scheme.Modules.pullback e).obj (GlobalTheory.LB.toMod N)) hle
  haveI := QCoh.appLE_isScalarTower e ((Scheme.Modules.pullback e).obj (GlobalTheory.LB.toMod N)) hle
  have f3 := Module.Free.of_equiv bc.equiv.symm
  refine (GlobalTheory.LB.exists_isGen_iff_isFrame hN).2 ((GlobalTheory.LB.exists_isFrame_iff_free hN (isAffineOpen_top E)).2 ?_)
  rw [← CommRing.Pic.mk_eq_one_iff_free]
  apply hinj
  rw [map_one]
  have : CommRing.Pic.mapRingHom (e.appLE ⊤ ⊤ le_top).hom = CommRing.Pic.mapAlgebra Γ(E, ⊤) Γ(B, ⊤) :=
    CommRing.Pic.mapRingHom_algebraMap
  rw [this, CommRing.Pic.mapAlgebra_apply, CommRing.Pic.mk_eq_one_iff_free]
  exact Module.Free.of_equiv (((CommRing.Pic.mk.linearEquiv _ _).baseChange _ Γ(B, ⊤) _ _).symm)
end GlobalTheory.BiextTriv
