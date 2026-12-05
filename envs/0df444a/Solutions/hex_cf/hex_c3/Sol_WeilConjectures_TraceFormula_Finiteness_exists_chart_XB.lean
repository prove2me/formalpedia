-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_chart_XB
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:34:20.341884+00:00
-- url     : https://prove2.me/submissions/87b4fc35-5b39-4123-9720-57ab40248706

import Mathlib
import Definitions.hex_2b.hex_8c.Def_WeilConjectures_TraceFormula_FinitenessRadGenChartHeavy
import Theorems.hex_ec.hex_5c.Thm_WeilConjectures_TraceFormula_Finiteness_exists_isPullback_normalization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_chart_XB`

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

attribute [local instance] ULift.algebra'

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p] (i j : Fin 2) (hij : i ≠ j)
  (B0 : Type) [CommRing B0] [Algebra A B0] [IsAffine (QB i0 p i j hij B0)]
  (B' : Type) [CommRing B'] [Algebra B0 B'] [Algebra A B'] [IsScalarTower A B0 B']
  [IsNoetherianRing B']

attribute [local instance] WeilConjectures.TraceFormula.Finiteness.algPolyMap WeilConjectures.TraceFormula.Finiteness.algC0 in

/-- The normalization over a chart is the spectrum of an integral closure -/
theorem _root_.solution (g' : B'[X])
    (hg' : (cB i j hij B') ⁻¹' Set.range (jB i0 B') = {x | g' ∉ x.asIdeal}) :
    ∃ ι : Spec (.of (integralClosure B'[X] (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0))) ⟶ XB i0 p B',
      IsOpenImmersion ι ∧ Set.range ι = πB i0 p B' ⁻¹' Set.range (cB i j hij B') ∧
      ι ≫ πB i0 p B' = Spec.map (CommRingCat.ofHom (algebraMap B'[X]
        (integralClosure B'[X] (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0)))) ≫ cB i j hij B' ∧
      ι ⁻¹' Set.range (toNormB i0 p B') = {x | algebraMap B'[X]
        (integralClosure B'[X] (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0)) g' ∉ x.asIdeal} ∧
      (IsFinite (πB i0 p B') → (algebraMap B'[X]
        (integralClosure B'[X] (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0))).Finite) ∧
      (AlgebraicGeometry.IsIntegral (U'B i0 p B') →
        Nonempty (Spec (.of (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0))) →
        IsDomain (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0)) := by
  obtain ⟨w, sq⟩ := exists_isPullback_T i0 p i j hij B0 B'
  obtain ⟨Ψ, sqΨ, -⟩ := exists_isPullback_normalization sq
  obtain ⟨e, he⟩ := exists_normalization_SpecMap B'[X] (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0)
  have hΨ : IsOpenImmersion Ψ := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    sqΨ.flip inferInstance
  have hcomp : e.hom ≫ Ψ ≫ πB i0 p B' = Spec.map (CommRingCat.ofHom (algebraMap B'[X]
      (integralClosure B'[X] (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0)))) ≫ cB i j hij B' := by
    rw [sqΨ.w, ← Category.assoc, he]
  have hrange : Set.range (e.hom ≫ Ψ) = πB i0 p B' ⁻¹' Set.range (cB i j hij B') := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.mpr e.hom.surjective, Set.image_univ,
      ← sqΨ.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.mpr (sqΨ.isoPullback.hom.surjective), Set.image_univ,
      Scheme.Pullback.range_fst]
  have hcomp' : (e.hom ≫ Ψ) ≫ (pB i0 p B' ≫ jB i0 B').fromNormalization =
      Spec.map (CommRingCat.ofHom (algebraMap B'[X]
        (integralClosure B'[X] (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0)))) ≫ cB i j hij B' := by
    rw [Category.assoc]
    exact hcomp
  refine ⟨e.hom ≫ Ψ, inferInstance, hrange, hcomp, ?_, fun hπ ↦ ?_, fun hU hne ↦ ?_⟩
  · ext x
    rw [Set.mem_preimage, range_toNormalization (pB i0 p B') (jB i0 B'), Set.mem_preimage,
      ← Scheme.Hom.comp_apply, hcomp', Scheme.Hom.comp_apply, ← Set.mem_preimage, hg']
    rfl
  · have : IsFinite (Scheme.Hom.fromNormalization (Spec.map (CommRingCat.ofHom
        (algebraMap B'[X] (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0))))) :=
      MorphismProperty.of_isPullback (P := @IsFinite) sqΨ hπ
    have h2 := (inferInstance : IsFinite (e.hom ≫ Scheme.Hom.fromNormalization (Spec.map
      (CommRingCat.ofHom (algebraMap B'[X] (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0))))))
    rw [he] at h2
    exact (IsFinite.SpecMap_iff _).mp h2
  · have : IsOpenImmersion w := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      sq.flip inferInstance
    have : AlgebraicGeometry.IsIntegral (Spec (.of (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0))) :=
      isIntegral_of_isOpenImmersion w
    exact (affine_isIntegral_iff _).mp this

end ChartXB

section C0Facts

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p] [Etale p]
  (i j : Fin 2) (hij : i ≠ j)
  (B0 : Type) [CommRing B0] [Algebra A B0] [IsAffine (QB i0 p i j hij B0)]

end C0Facts

end WeilConjectures.TraceFormula.Finiteness
end

end
