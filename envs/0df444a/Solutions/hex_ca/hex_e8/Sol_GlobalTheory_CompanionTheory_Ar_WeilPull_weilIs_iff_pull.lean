-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.WeilPull.weilIs_iff_pull
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:56:36.781594+00:00
-- url     : https://prove2.me/submissions/d354de48-0409-4b4d-a306-6e67192b52c1

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_ca.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeilPairingPullbackIff
import Theorems.hex_6d.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_WeilPull_comm_clause_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.WeilPull
variable {S S' : Scheme.{0}} {G : Over S} [GrpObj G] {A : Over S'} [GrpObj A] [IsCommMonObj A]
  {f : S' ⟶ S} {φ : A.left ⟶ G.left} (hp : IsGrpPullback A G f φ)
  {T : Over S'} {T₀ : Over S} (τ : T.left ⟶ T₀.left) (hτ : τ ≫ T₀.hom = T.hom ≫ f)
  {L₀ : LB G.left} {L₁ : LB A.left}
theorem solution (hp : IsGrpPullback A G f φ) (hL₀ : L₀.IsLB) (hL₁ : L₁.IsLB) (w : LB.Iso L₁ (L₀.pull φ))
    (hw : w.IsGen) {X : Scheme.{0}} (g : X ⟶ S') (k : ℤ) (x y : Over.mk g ⟶ A) (x₀ y₀ : Over.mk (g ≫ f) ⟶ G)
    (hx : x.left ≫ φ = x₀.left) (hy : y.left ≫ φ = y₀.left) (c : Γ(X, ⊤)ˣ) :
    WeilIs A L₁ k x y c ↔ WeilIs G L₀ k x₀ y₀ c := by
  have mv : ∀ (V : X.Opens) (q : Over.mk g ⟶ A) (q₀ : Over.mk (g ≫ f) ⟶ G), q.left ≫ φ = q₀.left →
      𝟙 _ ≫ (overResι (T := Over.mk (g ≫ f)) V ≫ q₀).left = (overResι (T := Over.mk g) V ≫ q).left ≫ φ :=
    fun V q q₀ h => by
      rw [Category.id_comp, Over.comp_left, Over.comp_left, Category.assoc, h]; rfl
  have key := fun V : X.Opens => comm_clause_iff (T := overRes (T := Over.mk g) V)
    (T₀ := overRes (T := Over.mk (g ≫ f)) V) hp (𝟙 _)
    (by
      rw [Category.id_comp]
      show V.ι ≫ g ≫ f = (V.ι ≫ g) ≫ f
      rw [Category.assoc]) (𝟙 _) (Category.id_comp _) (Category.id_comp _) hL₀ hL₁ w hw k
    (overResι (T := Over.mk g) V ≫ x) (overResι (T := Over.mk g) V ≫ y)
    (overResι (T := Over.mk (g ≫ f)) V ≫ x₀) (overResι (T := Over.mk (g ≫ f)) V ≫ y₀)
    (mv V x x₀ hx) (mv V y y₀ hy) (unitRes (T := Over.mk (g ≫ f)) V c) (unitRes (T := Over.mk g) V c)
    (fun Z r z => by rw [Category.comp_id]; rfl)
  constructor
  · intro H p
    obtain ⟨V, hV, h⟩ := H p
    exact ⟨V, hV, (key V).1 h⟩
  · intro H p
    obtain ⟨V, hV, h⟩ := H p
    exact ⟨V, hV, (key V).2 h⟩
