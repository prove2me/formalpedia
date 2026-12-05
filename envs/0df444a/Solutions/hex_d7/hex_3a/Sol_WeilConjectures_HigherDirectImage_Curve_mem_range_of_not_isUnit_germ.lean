-- Prove2me | solution 1 for WeilConjectures.HigherDirectImage.Curve.mem_range_of_not_isUnit_germ
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:21:53.24817+00:00
-- url     : https://prove2.me/submissions/897d722e-05a2-441e-9556-dd94e4d8353f

import Mathlib
import Definitions.hex_55.hex_83.Def_WeilConjectures_HigherDirectImage_CurveSecEval

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.HigherDirectImage.Curve.mem_range_of_not_isUnit_germ`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace WeilConjectures.HigherDirectImage.Curve

set_option backward.isDefEq.respectTransparency.types false

section Sec

variable {R : Type} [CommRing R] {X : Scheme.{0}} (c : X ⟶ Spec (.of R))
  (σ : Spec (.of R) ⟶ X)

variable {c σ}

/-- Zeros of a local equation lie on the section -/
theorem _root_.solution (hσ : σ ≫ c = 𝟙 _) {V : X.Opens} (hV : IsAffineOpen V)
    (hσV : ⊤ ≤ σ ⁻¹ᵁ V) {t : Γ(X, V)} (ht : RingHom.ker (secEval σ V hσV) = Ideal.span {t})
    {y : X} (hy : y ∈ V) (hu : ¬ IsUnit (X.presheaf.germ V y hy t)) : y ∈ Set.range σ := by
  set φ := secEval σ V hσV
  have hφ : Function.Surjective φ := secEval_surjective hσ V hσV
  set P := (hV.primeIdealOf ⟨y, hy⟩).asIdeal
  have htP : t ∈ P := (mem_primeIdealOf_iff hV ⟨y, hy⟩ t).2 hu
  have hker : RingHom.ker φ ≤ P := by
    rw [ht, Ideal.span_le, Set.singleton_subset_iff]
    exact htP
  have hq : (P.map φ).IsPrime := Ideal.map_isPrime_of_surjective hφ hker
  let q : Spec (.of R) := ⟨P.map φ, hq⟩
  refine ⟨q, ?_⟩
  have h1 := hV.comap_primeIdealOf_appLE V ⊤ (isAffineOpen_top _) hσV (x := q) trivial
  have h2 : hV.primeIdealOf ⟨σ q, hσV trivial⟩ = hV.primeIdealOf ⟨y, hy⟩ := by
    rw [← h1]
    ext1
    rw [PrimeSpectrum.comap_asIdeal, primeIdealOf_top_spec, Ideal.comap_comap]
    change Ideal.comap φ (P.map φ) = P
    rw [Ideal.comap_map_of_surjective' φ hφ, sup_eq_left.2 hker]
  exact congrArg Subtype.val (primeIdealOf_injective hV h2)

end Sec

end WeilConjectures.HigherDirectImage.Curve
end

end
