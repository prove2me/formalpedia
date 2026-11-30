-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LocFn.Transfer.eps_left_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:32:36.522804+00:00
-- url     : https://prove2.me/submissions/bccb1536-e3fe-4f35-b729-e2ac51e0d393

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEig
import Definitions.hex_b9.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEigenTangentsPullback
import Theorems.hex_90.hex_5e.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Transfer_epsMul_comp_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.LocFn
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFn GlobalTheory.CompanionTheory.Ar.LocFn.Transfer
open MonoidalCategory CartesianMonoidalCategory MonObj
variable {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [GrpObj G'] {f : S' ⟶ S}
  {φ : G'.left ⟶ G.left} {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.Ar.LocFn.Transfer
theorem _root_.solution (h : IsGrpPullback G' G f φ) (y : Sp R ⟶ S') (c : R) (u v : epsAt y ⟶ G') :
    (tanMap h y u).left = spMap (epsMul c) ≫ (tanMap h y v).left ↔ u.left = spMap (epsMul c) ≫ v.left := by
  rw [tanMap_left, tanMap_left]
  constructor
  · intro e
    refine left_eq_of_comp h ?_ ?_
    · rw [Category.assoc]; exact e
    · have h1 : u.left ≫ G'.hom = spMap (algebraMap R (DualNumber R)) ≫ y := Over.w u
      have h2 : v.left ≫ G'.hom = spMap (algebraMap R (DualNumber R)) ≫ y := Over.w v
      rw [Category.assoc, h1, h2, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        epsMul_comp_algebraMap]
  · intro e
    rw [e, Category.assoc]
end GlobalTheory.CompanionTheory.Ar.LocFn.Transfer
