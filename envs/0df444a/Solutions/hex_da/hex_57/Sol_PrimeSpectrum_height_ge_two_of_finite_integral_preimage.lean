-- Prove2me | solution 1 for PrimeSpectrum.height_ge_two_of_finite_integral_preimage
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:02.50224+00:00
-- url     : https://prove2.me/submissions/4a049ac6-b67c-416a-8234-67eaec2d1f1b

import Mathlib
import Theorems.hex_e7.hex_48.Thm_Algebra_integral_extension_hasGoingDown

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `PrimeSpectrum.height_ge_two_of_finite_integral_preimage`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

universe u v

private theorem height_comap_le_of_goingDown
    (A : Type u) (B : Type v) [hA : CommRing A] [hB : CommRing B]
    [hAB : Algebra A B] [hGoingDown : Algebra.HasGoingDown A B]
    (q : PrimeSpectrum B) :
    (PrimeSpectrum.comap (algebraMap A B) q).asIdeal.height ≤ q.asIdeal.height := by
  let p := PrimeSpectrum.comap (algebraMap A B) q
  have hheight : Order.height p ≤ Order.height q := by
    apply Order.height_le
    intro l hl
    letI hOver : q.asIdeal.LiesOver l.last.asIdeal := ⟨by
      rw [hl]
      rfl⟩
    obtain ⟨L, hlen, hlast, _⟩ :=
      Ideal.exists_ltSeries_of_hasGoingDown l q.asIdeal
    have hlastq : L.last = q := by
      simpa using hlast
    have hbound : (L.length : ℕ∞) ≤ Order.height q :=
      Order.length_le_height (le_of_eq hlastq)
    simpa only [hlen] using hbound
  calc
    p.asIdeal.height = Order.height p := PrimeSpectrum.height_eq_orderHeight p
    _ ≤ Order.height q := hheight
    _ = q.asIdeal.height := (PrimeSpectrum.height_eq_orderHeight q).symm

/-- Codimension at least two is preserved by finite extensions of a normal domain -/
theorem _root_.solution
    (A : Type u) (B : Type v) [hA : CommRing A] [hB : CommRing B]
    [hDomainA : IsDomain A] [hDomainB : IsDomain B] [hAB : Algebra A B]
    [hInjective : FaithfulSMul A B] [hFinite : Module.Finite A B]
    [hNormal : IsIntegrallyClosed A] (Z : Set (PrimeSpectrum A))
    (hZ : ∀ p ∈ Z, 2 ≤ p.asIdeal.height) :
    ∀ q ∈ (PrimeSpectrum.comap (algebraMap A B)) ⁻¹' Z,
      2 ≤ q.asIdeal.height := by
  letI hIntegral : Algebra.IsIntegral A B := inferInstance
  letI hGoingDown : Algebra.HasGoingDown A B :=
    Algebra.integral_extension_hasGoingDown A B
  intro q hq
  exact (hZ (PrimeSpectrum.comap (algebraMap A B) q) hq).trans
    (height_comap_le_of_goingDown A B q)

end
