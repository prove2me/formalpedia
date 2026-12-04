-- Prove2me | solution 1 for GlobalTheory.PowFibre.incl_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:20:15.953618+00:00
-- url     : https://prove2.me/submissions/c6b2fdb3-eac7-42f7-892d-11490c0ce293

import Mathlib
import Definitions.hex_d1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolomorphicUniformisationPowerThetaKeyDatu
import Definitions.hex_a7.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolarisedAbelianSchemePower
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_86.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TestObj
import Definitions.hex_cd.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPullbackEllipticModel
import Theorems.hex_8d.hex_70.Thm_GlobalTheory_PowFibre_left_ext
import Theorems.hex_09.hex_94.Thm_GlobalTheory_PowFibre_incl_pr
import Theorems.hex_b2.hex_d1.Thm_GlobalTheory_PowFibre_one_left
import Theorems.hex_84.hex_12.Thm_GlobalTheory_PowFibre_unit_pull
import Theorems.hex_94.hex_4b.Thm_GlobalTheory_PowUnif_one_left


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowFibre
variable {S S' : Scheme.{0}} {G₀ G : Over S} [GrpObj G₀] [GrpObj G] {G₀' G' : Over S'} [GrpObj G₀'] [GrpObj G']
  {j : ℕ} {f : S' ⟶ S} {φ : G'.left ⟶ G.left}
namespace GlobalTheory.PowFibre
theorem _root_.solution (p : Out.IsPowGrp G₀ G j) (p' : Out.IsPowGrp G₀' G' j) (h : IsGrpPullback G' G f φ)
    {φ₀ : G₀'.left ⟶ G₀.left} (hw : φ₀ ≫ G₀.hom = G₀'.hom ≫ f)
    (hφ₀ : ∀ i, φ₀ ≫ (p.pr i).left = (p'.pr i).left ≫ φ) (i : Fin j) :
    (incl p' i).left ≫ φ₀ = φ ≫ (incl p i).left := by
  refine left_ext p ?_ fun i' => ?_
  · rw [Category.assoc, hw, ← Category.assoc, Over.w, Category.assoc, Over.w, h.1.w]
  · rw [Category.assoc, hφ₀, ← Category.assoc, Category.assoc φ, ← Over.comp_left, ← Over.comp_left, incl_pr, incl_pr]
    split_ifs
    · simp
    · rw [one_left, one_left, Category.assoc, unit_pull h, ← Category.assoc, ← h.1.w, Category.assoc]
end GlobalTheory.PowFibre
