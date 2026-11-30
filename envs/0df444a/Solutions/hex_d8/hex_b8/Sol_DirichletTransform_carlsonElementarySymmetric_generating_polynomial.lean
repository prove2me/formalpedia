-- Prove2me | solution 1 for DirichletTransform.carlsonElementarySymmetric_generating_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:07:13.542187+00:00
-- url     : https://prove2.me/submissions/8930d7b6-f4f3-4ee9-a7ea-676fc87347e8

module
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Analysis.Analytic.Polynomial
public import Definitions.hex_ff.hex_cc.Def_Carlson_R_Recurrence_Coefficients

set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (w : ℂ) :
    (∏ i : ι, (1 + MvPolynomial.C w * MvPolynomial.X i)) =
      ∑ n ∈ Finset.range (Fintype.card ι + 1),
        MvPolynomial.C (w ^ n) * MvPolynomial.esymm ι ℂ n := by
  rw [Finset.prod_one_add, Finset.sum_powerset]
  simp only [Finset.card_univ]
  apply Finset.sum_congr rfl
  intro n _
  rw [MvPolynomial.esymm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hs).2, map_pow]
end DirichletTransform
