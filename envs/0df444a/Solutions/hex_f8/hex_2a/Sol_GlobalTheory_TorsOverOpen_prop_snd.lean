-- Prove2me | solution 1 for GlobalTheory.TorsOverOpen.prop_snd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:07:42.863591+00:00
-- url     : https://prove2.me/submissions/a0edb6a5-4a21-4f0c-855d-47cbd9e2e7ff

import Mathlib
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionFiniteFlatIff
import Definitions.hex_0c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteAndFlatMulAbelianSchemeStatement
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_ce.hex_66.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionRepresentableFiniteEtale
import Theorems.hex_01.hex_b0.Thm_GlobalTheory_TorsOverOpen_isPullback_incl
import Theorems.hex_a3.hex_38.Thm_GlobalTheory_TorsOverOpen_pullback_map_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
open GlobalTheory GlobalTheory.TorsOverOpen
open GlobalTheory.TorsionRepresent GlobalTheory.IndefiniteRowSideFullHecke.FlatTorsionIsomorphism
variable {S S' : Scheme.{0}} (f : S' ⟶ S) (G : Over S) [GrpObj G] (k : ℕ)
theorem solution (P : MorphismProperty Scheme.{0}) [P.IsStableUnderBaseChange]
    (h : P ((𝟙 ((Over.pullback f).obj G)) ^ k : (Over.pullback f).obj G ⟶ _).left) :
    P (pullback.snd (torsScheme G k).hom f) := by
  rw [← pullback_map_pow] at h
  have hη : η[G].left ≫ G.hom = 𝟙 S := Over.w η[G]
  have hι : (incl G k).left ≫ G.hom = (torsScheme G k).hom := Over.w _
  have hm : ((𝟙 G : G ⟶ G) ^ k).left ≫ G.hom = G.hom := Over.w _
  let s : S' ⟶ pullback G.hom f := pullback.lift (f ≫ η[G].left) (𝟙 _) (by
    rw [Category.assoc, hη]; simp)
  let a : pullback (torsScheme G k).hom f ⟶ pullback G.hom f :=
    pullback.lift (pullback.fst _ _ ≫ (incl G k).left) (pullback.snd _ _) (by
      rw [Category.assoc, hι, pullback.condition])
  let m : pullback G.hom f ⟶ pullback G.hom f := ((Over.pullback f).map ((𝟙 G : G ⟶ G) ^ k)).left
  have m1 : m ≫ pullback.fst G.hom f = pullback.fst G.hom f ≫ ((𝟙 G : G ⟶ G) ^ k).left := pullback.lift_fst _ _ _
  have m2 : m ≫ pullback.snd G.hom f = pullback.snd G.hom f := pullback.lift_snd _ _ _
  have a1 : a ≫ pullback.fst G.hom f = pullback.fst _ _ ≫ (incl G k).left := pullback.lift_fst _ _ _
  have a2 : a ≫ pullback.snd G.hom f = pullback.snd _ _ := pullback.lift_snd _ _ _
  have s1 : s ≫ pullback.fst G.hom f = f ≫ η[G].left := pullback.lift_fst _ _ _
  have s2 : s ≫ pullback.snd G.hom f = 𝟙 _ := pullback.lift_snd _ _ _
  have hr : IsPullback (pullback.fst G.hom f) m ((𝟙 G : G ⟶ G) ^ k).left (pullback.fst G.hom f) := by
    refine IsPullback.of_bot ?_ m1.symm (IsPullback.of_hasPullback G.hom f)
    rw [hm, m2]
    exact IsPullback.of_hasPullback G.hom f
  have ho := (IsPullback.of_hasPullback (torsScheme G k).hom f).paste_horiz (isPullback_incl G k)
  have hl : IsPullback a (pullback.snd (torsScheme G k).hom f) m s := by
    refine IsPullback.of_right ?_ ?_ hr
    · rw [a1, s1]
      exact ho
    · apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, m1, s1, ← Category.assoc, a1]
        exact ho.w
      · rw [Category.assoc, Category.assoc, m2, s2, a2, Category.comp_id]
  exact MorphismProperty.of_isPullback hl h
