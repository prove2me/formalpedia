-- Prove2me | solution 1 for WeilConjectures.HigherDirectImage.Curve.exists_secLocalEq
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:21:52.124186+00:00
-- url     : https://prove2.me/submissions/93f51ca7-784f-47f1-bd3e-e0b6af39b93b

import Mathlib
import Definitions.hex_9d.hex_74.Def_WeilConjectures_HigherDirectImage_CurveSecLocalEq
import Theorems.hex_fd.hex_9e.Thm_AlgebraicGeometry_exists_ker_stalkMap_eq_span_and_maximalIdeal_eq_of_section_of_smoothOfRelativeDimension_one

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.HigherDirectImage.Curve.exists_secLocalEq`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry IsLocalRing

namespace WeilConjectures.HigherDirectImage.Curve

set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] [IsLocalRing R] {X : Scheme.{0}} {c : X ⟶ Spec (.of R)}
  {σ : Spec (.of R) ⟶ X}

/-- A section of a smooth curve over a local ring has a local equation -/
theorem _root_.solution [SmoothOfRelativeDimension 1 c] (hσ : σ ≫ c = 𝟙 _) :
    ∃ (V : X.Opens) (_ : IsAffineOpen V) (hσV : ⊤ ≤ σ ⁻¹ᵁ V) (t : Γ(X, V)),
      RingHom.ker (secEval σ V hσV) = Ideal.span {t} := by
  classical
  set p := σ (closedPoint R) with hp
  obtain ⟨V₀, hV₀, hpV₀, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show p ∈ (⊤ : X.Opens) from trivial)
  have hσV₀ := top_le_preimage_of_closedPoint_mem hpV₀
  set φ := secEval σ V₀ hσV₀ with hφdef
  have hφ : Function.Surjective φ := secEval_surjective hσ V₀ hσV₀

  have : Smooth c := SmoothOfRelativeDimension.smooth (n := 1) (f := c)
  let _ : Algebra R Γ(X, V₀) := (secPull c V₀).toAlgebra
  have : Algebra.FinitePresentation R Γ(X, V₀) := secPull_finitePresentation hV₀
  let φ' : Γ(X, V₀) →ₐ[R] R :=
    { φ with commutes' := fun r ↦ secEval_secPull hσ V₀ hσV₀ r }
  obtain ⟨S, hS⟩ : (RingHom.ker φ).FG := Algebra.FinitePresentation.ker_fG_of_surjective φ' hφ

  obtain ⟨t₀, ht₀, -⟩ :=
    exists_ker_stalkMap_eq_span_and_maximalIdeal_eq_of_section_of_smoothOfRelativeDimension_one
      c σ hσ
  set M := (hV₀.primeIdealOf ⟨p, hpV₀⟩).asIdeal.primeCompl
  let _ : Algebra Γ(X, V₀) (X.presheaf.stalk p) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨p, hpV₀⟩
  have hloc : IsLocalization M (X.presheaf.stalk p) := hV₀.isLocalization_stalk ⟨p, hpV₀⟩
  have halg : ∀ f, algebraMap Γ(X, V₀) (X.presheaf.stalk p) f = X.presheaf.germ V₀ p hpV₀ f :=
    fun _ ↦ rfl
  obtain ⟨⟨a, u⟩, hau⟩ := IsLocalization.mk'_surjective M t₀
  dsimp only at hau
  have hK : RingHom.ker (σ.stalkMap (closedPoint R)).hom =
      Ideal.span {X.presheaf.germ V₀ p hpV₀ a} := by
    rw [ht₀, ← halg, ← IsLocalization.mk'_spec (S := X.presheaf.stalk p) a u, hau,
      Ideal.span_singleton_mul_right_unit (IsLocalization.map_units _ u)]
  have hgerm : ∀ f, f ∈ RingHom.ker φ ↔
      X.presheaf.germ V₀ p hpV₀ f ∈ RingHom.ker (σ.stalkMap (closedPoint R)).hom := by
    intro f
    rw [RingHom.mem_ker, RingHom.mem_ker, hφdef,
      ← stalkClosedPointIso_stalkMap_germ hσV₀ hpV₀ f]
    constructor
    · intro h
      exact (ConcreteCategory.injective_of_mono_of_preservesPullback
        (stalkClosedPointIso (.of R)).hom) (h.trans (map_zero _).symm)
    · intro h
      change (stalkClosedPointIso (.of R)).hom ((σ.stalkMap (closedPoint R)).hom _) = 0
      rw [h, map_zero]
  have ha0 : φ a = 0 := by
    rw [← RingHom.mem_ker, hgerm, hK]
    exact Ideal.mem_span_singleton_self _

  have key : ∀ f ∈ RingHom.ker φ, ∃ h ∈ M, ∃ e : Γ(X, V₀), h * f = e * a := by
    intro f hf
    rw [hgerm, hK, Ideal.mem_span_singleton'] at hf
    obtain ⟨b, hb⟩ := hf
    obtain ⟨⟨e, v⟩, rfl⟩ := IsLocalization.mk'_surjective M b
    rw [← halg, ← halg, mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_iff_eq_mul,
      ← map_mul] at hb
    obtain ⟨w, hw⟩ := IsLocalization.exists_of_eq (M := M) hb
    exact ⟨w * v, M.mul_mem w.2 v.2, w * e, by linear_combination hw.symm⟩
  choose! hh hhM ee hee using fun f (hf : f ∈ S) ↦ key f (hS ▸ Ideal.subset_span hf)
  set g := ∏ f ∈ S, hh f
  have hgM : g ∈ M := prod_mem fun f hf ↦ hhM f hf
  have hgI : ∀ f ∈ RingHom.ker φ, ∃ e : Γ(X, V₀), g * f = e * a := by
    intro f hf
    rw [← hS] at hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      refine ⟨(∏ f' ∈ S.erase f, hh f') * ee f, ?_⟩
      change (∏ f' ∈ S, hh f') * f = _
      rw [← Finset.prod_erase_mul S hh hf, mul_assoc, hee f hf, mul_assoc]
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨e₁, he₁⟩ := hx
      obtain ⟨e₂, he₂⟩ := hy
      exact ⟨e₁ + e₂, by rw [mul_add, he₁, he₂, add_mul]⟩
    | smul r x _ hx =>
      obtain ⟨e, he⟩ := hx
      exact ⟨r * e, by rw [smul_eq_mul, mul_left_comm, he, mul_assoc]⟩

  have hpV : p ∈ X.basicOpen g := by
    rw [X.mem_basicOpen g p hpV₀, ← halg]
    exact IsLocalization.map_units _ ⟨g, hgM⟩
  have hσV := top_le_preimage_of_closedPoint_mem hpV
  set res := X.presheaf.map (homOfLE (X.basicOpen_le g)).op with hres
  refine ⟨X.basicOpen g, hV₀.basicOpen g, hσV, res a, ?_⟩
  have hev : ∀ x, secEval σ _ hσV (res x) = φ x := secEval_res _ hσV hσV₀
  let _ : Algebra Γ(X, V₀) Γ(X, X.basicOpen g) := res.hom.toAlgebra
  have hAway : IsLocalization.Away g Γ(X, X.basicOpen g) := hV₀.isLocalization_basicOpen g
  have hres_alg : ∀ x, algebraMap Γ(X, V₀) Γ(X, X.basicOpen g) x = res x := fun _ ↦ rfl
  ext s
  constructor
  · intro hs
    rw [RingHom.mem_ker] at hs
    obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, hb⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) s
    dsimp only at hb
    have hb' : s * res (g ^ n) = res b := by
      rw [← hb, ← hres_alg, ← hres_alg, IsLocalization.mk'_spec]
    have hb0 : φ b = 0 := by rw [← hev, ← hb', map_mul, hs, zero_mul]
    obtain ⟨e, he⟩ := hgI b hb0
    have hu : IsUnit (res (g ^ (n + 1))) := by
      rw [← hres_alg]
      exact IsLocalization.map_units _ (⟨g ^ (n + 1), n + 1, rfl⟩ : Submonoid.powers g)
    have hmul : res (g ^ (n + 1)) * s = res e * res a := by
      rw [pow_succ, map_mul, mul_comm (res (g ^ n)), mul_assoc, mul_comm (res (g ^ n)), hb',
        ← map_mul, he, map_mul]
    rw [Ideal.mem_span_singleton']
    refine ⟨↑hu.unit⁻¹ * res e, ?_⟩
    calc ↑hu.unit⁻¹ * res e * res a = ↑hu.unit⁻¹ * (↑hu.unit * s) := by
          rw [mul_assoc, ← hmul, hu.unit_spec]
      _ = s := Units.inv_mul_cancel_left _ _
  · intro hs
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hs
    rw [RingHom.mem_ker, map_mul, hev, ha0, mul_zero]

end WeilConjectures.HigherDirectImage.Curve
end

end
