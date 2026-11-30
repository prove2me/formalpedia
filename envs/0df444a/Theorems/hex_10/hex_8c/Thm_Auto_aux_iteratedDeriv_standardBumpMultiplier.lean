-- Prove2me | Theorems.hex_10.hex_8c.Thm_Auto_aux_iteratedDeriv_standardBumpMultiplier
-- name    : Auto.aux_iteratedDeriv_standardBumpMultiplier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:46:22.945044+00:00
-- url     : https://prove2.me/theorems/108c5488-ed78-4297-8624-ae64cea7b655
-- title:
--   Auto: aux iterated Deriv standard Bump Multiplier
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierDerivativeEstimate`, this is the exact iterated-derivative
--   formula for the polynomial Fourier multiplier $(2\pi i\xi)^m$.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3167-L3183
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3167-L3183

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

theorem Auto.aux_iteratedDeriv_standardBumpMultiplier (m q : ℕ) (x : ℝ) :
    iteratedDeriv q
      (fun t : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ m) x =
      (2 * (Real.pi : ℂ) * Complex.I) ^ m *
        (m.descFactorial q : ℂ) * (x : ℂ) ^ (m - q) := by sorry
