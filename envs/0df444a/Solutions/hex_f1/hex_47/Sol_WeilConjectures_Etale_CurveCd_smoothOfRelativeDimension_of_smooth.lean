-- Prove2me | solution 1 for WeilConjectures.Etale.CurveCd.smoothOfRelativeDimension_of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:50.864718+00:00
-- url     : https://prove2.me/submissions/a9208d56-9002-487f-b945-51914dca99ec

import Mathlib
import Definitions.hex_e1.hex_24.Def_WeilConjectures_Etale_HigherDirectImageLocal
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction
import Theorems.hex_a3.hex_31.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_topologicalKrullDim_preimage_singleton_eq

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.CurveCd.smoothOfRelativeDimension_of_smooth`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.CurveCd

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K]

/-- A smooth irreducible scheme of dimension n over a field is smooth of relative dimension n -/
theorem _root_.solution {X : Scheme.{0}} (cX : X ⟶ Spec (.of K)) [Smooth cX]
    [IrreducibleSpace X] (n : ℕ) (hdim : topologicalKrullDim X = n) :
    SmoothOfRelativeDimension n cX := by

  have hfib : ∀ {W : Scheme.{0}} (g : W ⟶ Spec (.of K)) (m : ℕ) [SmoothOfRelativeDimension m g]
      (w : W), topologicalKrullDim W = m := by
    intro W g m _ w
    have h := SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq g m (g w)
      ⟨w, rfl⟩
    have hu : g.base ⁻¹' {g w} = Set.univ := Set.eq_univ_of_forall fun z ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact Subsingleton.elim _ _
    rw [hu, IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ W).isHomeomorph] at h
    exact h

  have hchart : ∀ x : X, ∃ (U : (Spec (.of K)).Opens) (hU : IsAffineOpen U) (V : X.Opens)
      (hV : IsAffineOpen V) (_ : x ∈ V) (e : V ≤ cX ⁻¹ᵁ U) (m : ℕ),
      RingHom.IsStandardSmoothOfRelativeDimension m (cX.appLE U V e).hom := by
    intro x
    obtain ⟨U, hU, V, hV, hx, e, h⟩ := Smooth.exists_isStandardSmooth cX x
    letI := (cX.appLE U V e).hom.toAlgebra
    obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := h.toAlgebra.out
    exact ⟨U, hU, V, hV, hx, e, P.dimension, ⟨⟨ι, σ, ‹_›, ‹_›, P, rfl⟩⟩⟩
  have hdimV : ∀ (U : (Spec (.of K)).Opens) (hU : IsAffineOpen U) (V : X.Opens)
      (hV : IsAffineOpen V) (e : V ≤ cX ⁻¹ᵁ U) (m : ℕ),
      RingHom.IsStandardSmoothOfRelativeDimension m (cX.appLE U V e).hom →
      SmoothOfRelativeDimension m (hV.fromSpec ≫ cX) := by
    intro U hU V hV e m h
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec cX hU hV e]
    haveI : SmoothOfRelativeDimension m (Spec.map (cX.appLE U V e)) :=
      HasRingHomProperty.Spec_iff.mpr (RingHom.locally_of
        (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := m)) _ h)
    have h' : SmoothOfRelativeDimension (m + 0) (Spec.map (cX.appLE U V e) ≫ hU.fromSpec) :=
      inferInstance
    rwa [Nat.add_zero] at h'
  obtain ⟨U₀, hU₀, V₀, hV₀, hx₀, e₀, n₀, h₀⟩ := hchart (Classical.arbitrary X)

  have hn : ∀ x : X, ∀ (U : (Spec (.of K)).Opens) (hU : IsAffineOpen U) (V : X.Opens)
      (hV : IsAffineOpen V) (_ : x ∈ V) (e : V ≤ cX ⁻¹ᵁ U) (m : ℕ),
      RingHom.IsStandardSmoothOfRelativeDimension m (cX.appLE U V e).hom → m = n₀ := by
    intro x U hU V hV hx e m h
    haveI := hdimV U hU V hV e m h
    haveI := hdimV U₀ hU₀ V₀ hV₀ e₀ n₀ h₀
    obtain ⟨z, hz, hz₀⟩ := nonempty_preirreducible_inter V.isOpen V₀.isOpen ⟨x, hx⟩ ⟨_, hx₀⟩
    rw [← hV.range_fromSpec] at hz
    rw [← hV₀.range_fromSpec] at hz₀
    obtain ⟨a, ha⟩ := hz
    obtain ⟨b, hb⟩ := hz₀
    obtain ⟨w, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := hV.fromSpec)
      (g := hV₀.fromSpec) a b (ha.trans hb.symm)
    haveI : SmoothOfRelativeDimension (0 + m)
        (pullback.fst hV.fromSpec hV₀.fromSpec ≫ hV.fromSpec ≫ cX) := inferInstance
    haveI : SmoothOfRelativeDimension (0 + n₀)
        (pullback.snd hV.fromSpec hV₀.fromSpec ≫ hV₀.fromSpec ≫ cX) := inferInstance
    have h1 := hfib (pullback.fst hV.fromSpec hV₀.fromSpec ≫ hV.fromSpec ≫ cX) (0 + m) w
    have h2 := hfib (pullback.snd hV.fromSpec hV₀.fromSpec ≫ hV₀.fromSpec ≫ cX) (0 + n₀) w
    have h3 : (0 + m : ℕ) = 0 + n₀ := by exact_mod_cast h1.symm.trans h2
    omega
  haveI hX : SmoothOfRelativeDimension n₀ cX := ⟨fun x ↦ by
    obtain ⟨U, hU, V, hV, hx, e, m, h⟩ := hchart x
    exact ⟨U, hU, V, hV, hx, e, hn x U hU V hV hx e m h ▸ h⟩⟩
  have h := hfib cX n₀ (Classical.arbitrary X)
  rw [hdim] at h
  have hnn : n = n₀ := by exact_mod_cast h
  subst hnn
  exact hX

end WeilConjectures.Etale.CurveCd
end

end
