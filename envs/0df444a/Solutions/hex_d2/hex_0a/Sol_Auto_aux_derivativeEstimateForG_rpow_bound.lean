-- Prove2me | solution 1 for Auto.aux_derivativeEstimateForG_rpow_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:37:04.02246+00:00
-- url     : https://prove2.me/submissions/fc8db83f-e858-4ab0-b113-f802f4a66696

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution {N : ℕ} {nu x : ℝ}
    (hnu : -1 ≤ nu) (hnu0 : nu ≤ 0)
    (hxa : x ≤ Real.exp (-3 * Real.pi / 16)) :
    (1 - x) ^ (nu - (N : ℝ)) ≤
      (1 - Real.exp (-3 * Real.pi / 16)) ^ (-((N + 1 : ℕ) : ℝ)) := by
  let a : ℝ := 1 - Real.exp (-3 * Real.pi / 16)
  have hexp : Real.exp (-3 * Real.pi / 16) < 1 := by
    rw [← Real.exp_zero, Real.exp_lt_exp]
    have : 0 < Real.pi := Real.pi_pos
    linarith
  have ha0 : 0 < a := by
    dsimp [a]
    linarith
  have ha1 : a ≤ 1 := by
    dsimp [a]
    have : 0 < Real.exp (-3 * Real.pi / 16) := Real.exp_pos _
    linarith
  have hbase : a ≤ 1 - x := by
    dsimp [a]
    linarith
  have hpow1 : (1 - x) ^ (nu - (N : ℝ)) ≤ a ^ (nu - (N : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos ha0 hbase (by
      have hN : (0 : ℝ) ≤ N := by positivity
      linarith)
  have hexponents : -((N + 1 : ℕ) : ℝ) ≤ nu - (N : ℝ) := by
    push_cast
    linarith
  exact hpow1.trans (Real.rpow_le_rpow_of_exponent_ge ha0 ha1 hexponents)
end Auto
