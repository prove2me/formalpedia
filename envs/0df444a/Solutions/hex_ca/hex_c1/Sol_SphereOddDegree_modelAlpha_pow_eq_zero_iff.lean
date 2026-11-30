-- Prove2me | solution 1 for SphereOddDegree.modelAlpha_pow_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:50:39.138918+00:00
-- url     : https://prove2.me/submissions/3b6a5962-3bf5-422d-9ebe-8cc993ad832d

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Dimension.Finrank
import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel

set_option autoImplicit true
open Polynomial
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n k : ℕ) :
    (modelAlpha n) ^ k = 0 ↔ n + 1 ≤ k := by
  unfold modelAlpha RPnCohomologyRingModel
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    rw [Polynomial.X_pow_dvd_iff] at h
    have := h k (by omega)
    rw [Polynomial.coeff_X_pow, if_pos rfl] at this
    exact one_ne_zero this
  · intro h
    exact pow_dvd_pow X h
end SphereOddDegree
