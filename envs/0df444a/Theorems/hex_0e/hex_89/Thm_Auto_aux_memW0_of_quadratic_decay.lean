-- Prove2me | Theorems.hex_0e.hex_89.Thm_Auto_aux_memW0_of_quadratic_decay
-- name    : Auto.aux_memW0_of_quadratic_decay
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:35:52.866873+00:00
-- url     : https://prove2.me/theorems/0e89c63e-e414-5c43-b0e3-96b09f78e7da
-- title:
--   Auto: aux mem W0 of quadratic decay
-- statement:
--   For `Auto.smoothDecay`, a continuous function with the
--    displayed quadratic majorant has
--   an integrable unit local supremum and hence lies in $W_0$.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L203-L237
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L203-L237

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

theorem Auto.aux_memW0_of_quadratic_decay {f : ℝ → ℂ} (c : ℝ) (hc : 0 ≤ c)
    (hcont : Continuous f)
    (hdecay : ∀ x : ℝ, ‖f x‖ ≤ c * (1 + x ^ 2)⁻¹) : MemW0 f := by sorry
