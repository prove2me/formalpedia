-- Prove2me | solution 1 for Auto.aux_iteratedDeriv_complexOfReal_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:19:01.2965+00:00
-- url     : https://prove2.me/submissions/a882a55e-0a07-40fe-8563-47e4f343f22a

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_80.hex_fd.Thm_Auto_aux_deriv_complexOfReal_pow

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (m q : ℕ) (x : ℝ) :
    iteratedDeriv q (fun t : ℝ => (t : ℂ) ^ m) x =
      (m.descFactorial q : ℂ) * (x : ℂ) ^ (m - q) := by
  induction q generalizing x with
  | zero => simp
  | succ q ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv q (fun t : ℝ => (t : ℂ) ^ m) =
        fun t : ℝ => (m.descFactorial q : ℂ) * (t : ℂ) ^ (m - q) := by
      funext t
      exact ih t
    rw [hfun]
    have hd : DifferentiableAt ℝ (fun t : ℝ => (t : ℂ) ^ (m - q)) x :=
      (((hasDerivAt_id (x : ℂ)).pow (m - q)).comp_ofReal).differentiableAt
    rw [deriv_const_mul _ hd, aux_deriv_complexOfReal_pow,
      Nat.descFactorial_succ]
    by_cases hqm : q < m
    · have hsub : m - q - 1 = m - (q + 1) := by omega
      rw [hsub]
      have hcast : ((m - q : ℕ) : ℂ) = (m : ℂ) - (q : ℂ) := by
        rw [Nat.cast_sub (by omega : q ≤ m)]
      rw [hcast]
      push_cast
      rw [hcast]
      ring
    · have hmq : m ≤ q := by omega
      have hzero : m - q = 0 := Nat.sub_eq_zero_of_le hmq
      rw [hzero]
      simp
end Auto
