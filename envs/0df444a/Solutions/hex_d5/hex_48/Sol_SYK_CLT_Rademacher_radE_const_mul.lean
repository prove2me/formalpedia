-- Prove2me | solution 1 for SYK.CLT.Rademacher.radE_const_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:09:16.651745+00:00
-- url     : https://prove2.me/submissions/4cd4271a-8e8b-4335-8e96-07c991b26345

module
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_bc.hex_74.Def_SYK_CLT_Chaos_CliffordSignParity
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Definitions.hex_b7.hex_39.Def_SYK_CLT_Chaos_Rademacher

set_option autoImplicit true
@[expose] public section
public section
open Finset Real
open SYK.GaussianChaos
open SYK SYK.CLT SYK.CLT.Rademacher
namespace SYK.CLT.Rademacher
theorem _root_.solution (N : ℕ) (a : ℝ) (f : (Fin N → Bool) → ℝ) :
    radE N (fun ε => a * f ε) = a * radE N f := by
  unfold radE
  rw [← mul_sum]; ring
end SYK.CLT.Rademacher
