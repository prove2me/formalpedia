-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.sec_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:10:17.179148+00:00
-- url     : https://prove2.me/submissions/9104fe98-7b2e-45ba-8777-7871d0fe5a7c

import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_a8.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LevelFrameOfLaws
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace NumberField
  IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1
open scoped CategoryTheory.Obj
variable {X X' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {V : Type} [CommRing V] (p : X ⟶ Sp V) (s t : LB.Sec L) (a : V) :
    (∀ i, s.f i = constFn p _ a * t.f i) ↔
      ∀ i, ∀ y ∈ L.U i, gs (𝟙 X) y _ (s.f i) = cst p y a * gs (𝟙 X) y _ (t.f i) := by
  have G1 : ∀ (W : X.Opens) (y : X) (hy : y ∈ W) (f : Γ(X, W)),
      gs (𝟙 X) y W f = (X.presheaf.germ W y hy).hom f := by
    intro W y hy f
    unfold gs
    rw [dif_pos (show (𝟙 X : X ⟶ X) y ∈ W from hy)]
    first
    | rfl
    | (simp only [Scheme.id_app, CommRingCat.hom_id, RingHom.id_apply]; rfl)
  have G2 : ∀ i (y : X) (hy : y ∈ L.U i),
      cst p y a = (X.presheaf.germ (L.U i) y hy).hom (constFn p (L.U i) a) := by
    intro i y hy
    unfold cst gs constFn
    rw [dif_pos (by trivial)]
    unfold Scheme.Hom.appLE
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    have e := congrArg (fun φ => CommRingCat.Hom.hom φ ((CommRingCat.Hom.hom (p.app ⊤))
        ((CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of V)).inv) a)))
      (X.presheaf.germ_res (homOfLE (show L.U i ≤ p ⁻¹ᵁ ⊤ from le_top)) y hy)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e
    rw [e]
  constructor
  · intro h i y hy
    rw [G1 _ y hy, G1 _ y hy, G2 i y hy, h i, map_mul]
  · intro h i
    apply TopCat.Presheaf.section_ext X.sheaf
    intro y hy
    have e := h i y hy
    rw [G1 _ y hy, G1 _ y hy, G2 i y hy, ← map_mul] at e
    exact e
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
