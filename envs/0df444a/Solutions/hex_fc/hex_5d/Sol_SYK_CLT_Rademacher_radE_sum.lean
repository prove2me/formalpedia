-- Prove2me | solution 1 for SYK.CLT.Rademacher.radE_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:09:38.970958+00:00
-- url     : https://prove2.me/submissions/796bb218-5036-4bc9-8150-ff0a547358fe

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
theorem _root_.solution (N : ℕ) {ι : Type*} (s : Finset ι) (f : ι → (Fin N → Bool) → ℝ) :
    radE N (fun ε => ∑ i ∈ s, f i ε) = ∑ i ∈ s, radE N (f i) := by
  unfold radE
  rw [sum_comm, mul_sum]
end SYK.CLT.Rademacher
