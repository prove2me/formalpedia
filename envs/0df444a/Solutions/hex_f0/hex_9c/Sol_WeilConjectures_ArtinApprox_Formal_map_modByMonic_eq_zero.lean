-- Prove2me | solution 1 for WeilConjectures.ArtinApprox.Formal.map_modByMonic_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:56:00.961226+00:00
-- url     : https://prove2.me/submissions/d6ca9909-73d8-41a4-abf3-2806470b3044

import Mathlib
import Definitions.hex_0f.hex_ed.Def_WeilConjectures_ArtinApprox_FormalWeierstrass

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.ArtinApprox.Formal.map_modByMonic_eq_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.ArtinApprox.Formal

open MvPowerSeries

universe u

variable {K : Type u} [Field K] {n : ℕ}

variable {P : Polynomial (MvPowerSeries (Fin n) K)}

/-- Divisibility of embedded polynomials forces the image of the remainder to vanish -/
theorem _root_.solution {B : Type*} [CommRing B] (φ : B →+* MvPowerSeries (Fin n) K)
    {Agen H : Polynomial B} (hA : Agen.Monic)
    (hP : (Agen.map φ).IsDistinguishedAt (IsLocalRing.maximalIdeal _))
    (hdvd : embedPoly K n (Agen.map φ) ∣ embedPoly K n (H.map φ)) :
    (H %ₘ Agen).map φ = 0 := by
  have hB : Nontrivial B := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have : Agen.map φ = 0 := by rw [Subsingleton.elim Agen 0, Polynomial.map_zero]
    exact hP.monic.ne_zero this
  have hdeg : ((H %ₘ Agen).map φ).degree < (Agen.map φ).natDegree := by
    rw [hA.natDegree_map]
    calc ((H %ₘ Agen).map φ).degree ≤ (H %ₘ Agen).degree := Polynomial.degree_map_le
      _ < Agen.degree := Polynomial.degree_modByMonic_lt H hA
      _ = Agen.natDegree := Polynomial.degree_eq_natDegree hA.ne_zero
  refine eq_zero_of_dvd_of_eq_mul_add hP hdeg hdvd (Q := embedPoly K n ((H /ₘ Agen).map φ)) ?_
  conv_lhs => rw [← Polynomial.modByMonic_add_div H Agen]
  rw [Polynomial.map_add, Polynomial.map_mul, map_add, map_mul]
  exact add_comm _ _

end WeilConjectures.ArtinApprox.Formal
end

end
