-- Prove2me | solution 1 for SphereOddDegree.modelAlpha_finrank
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:20.041399+00:00
-- url     : https://prove2.me/submissions/e78dc87d-93ab-4283-966a-b034337b362d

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
theorem _root_.solution (n : ℕ) :
    Module.finrank (ZMod 2) (RPnCohomologyRingModel n) = n + 1 := by
  -- `RPnCohomologyRingModel n` is definitionally `AdjoinRoot (X^(n+1))`, whose monic
  -- power basis `1, root, …, root^n` has dimension `natDegree (X^(n+1)) = n+1`.
  have hmonic : (((X : (ZMod 2)[X]) ^ (n + 1))).Monic := monic_X_pow _
  have h := (AdjoinRoot.powerBasis' hmonic).finrank
  rw [AdjoinRoot.powerBasis'_dim, natDegree_X_pow] at h
  exact h
end SphereOddDegree
