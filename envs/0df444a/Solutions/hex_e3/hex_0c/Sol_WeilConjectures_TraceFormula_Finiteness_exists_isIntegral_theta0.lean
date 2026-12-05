-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_isIntegral_theta0
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:34:21.37035+00:00
-- url     : https://prove2.me/submissions/5ed53ab8-b62f-4355-bf16-39f0bf8fb5dc

import Mathlib
import Definitions.hex_0c.hex_bb.Def_WeilConjectures_TraceFormula_FinitenessRadGenChart

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_isIntegral_theta0`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

section Q

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) (i j : Fin 2) (hij : i ≠ j)
  (B : Type) [CommRing B] [Algebra A B]

end Q

section BC

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) (i j : Fin 2) (hij : i ≠ j)
  (B0 : Type) [CommRing B0] [Algebra A B0] [IsAffine (QB i0 p i j hij B0)]

variable (B' : Type) [CommRing B'] [Algebra B0 B'] [Algebra A B'] [IsScalarTower A B0 B']

end BC

section ChartXB

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p] (i j : Fin 2) (hij : i ≠ j)
  (B0 : Type) [CommRing B0] [Algebra A B0] [IsAffine (QB i0 p i j hij B0)]
  (B' : Type) [CommRing B'] [Algebra B0 B'] [Algebra A B'] [IsScalarTower A B0 B']
  [IsNoetherianRing B']

end ChartXB

section C0Facts

attribute [local instance] ULift.algebra'

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p] [Etale p]
  (i j : Fin 2) (hij : i ≠ j)
  (B0 : Type) [CommRing B0] [Algebra A B0] [IsAffine (QB i0 p i j hij B0)]

variable (g0 : B0[X])
  (hg0 : (cB i j hij B0) ⁻¹' Set.range (jB i0 B0) = {x | g0 ∉ x.asIdeal})

include hg0 in

/-- Elements of the chart ring are integral after multiplying by a power of the equation -/
theorem _root_.solution (c : C0 i0 p i j hij B0) :
    letI := (theta0 i0 p i j hij B0).hom.toAlgebra
    ∃ n : ℕ, IsIntegral B0[X] ((theta0 i0 p i j hij B0).hom g0 ^ n * c) := by
  have : IsFinite (pullback.snd (pB i0 p B0) (pullback.fst (jB i0 B0) (cB i j hij B0))) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  refine exists_isIntegral_of_factor (theta0 i0 p i j hij B0) (R := .of B0[X]) g0
    ((QB i0 p i j hij B0).isoSpec.inv ≫
      (pullbackRightPullbackFstIso (jB i0 B0) (cB i j hij B0) (pB i0 p B0)).inv ≫
      pullback.snd (pB i0 p B0) (pullback.fst (jB i0 B0) (cB i j hij B0)))
    (pullback.snd (jB i0 B0) (cB i j hij B0)) ?_ ?_ c
  · rw [Scheme.Pullback.range_snd, hg0]
  · rw [specMap_theta0, Category.assoc, Category.assoc]
    congr 1
    rw [Iso.inv_comp_eq, pullbackRightPullbackFstIso_hom_snd]

end C0Facts

end WeilConjectures.TraceFormula.Finiteness
end

end
