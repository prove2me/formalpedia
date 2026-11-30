-- Prove2me | Theorems.hex_05.hex_fd.Thm_Auto_aux_secondGaussian_linf_tail_bound
-- name    : Auto.aux_secondGaussian_linf_tail_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:54:51.158917+00:00
-- url     : https://prove2.me/theorems/05fd208c-305b-4037-8bfe-fec802b0cb6d
-- title:
--   Auto: aux second Gaussian linf tail bound
-- statement:
--   For `Auto.secondGaussianEstimate`, a pointwise closed-tail
--    majorant gives the stated
--   uniform derivative estimate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13474-L13484
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13474-L13484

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

theorem Auto.aux_secondGaussian_linf_tail_bound {g : ℝ → ℂ} (A : ℝ) (hA : 0 ≤ A)
    (hpoint : ∀ x : ℝ,
      ‖g x‖ ≤ A * (if (1 / 2 : ℝ) ≤ |x| then |x| ^ (-2 : ℝ) else 0)) :
    sSup (Set.range fun x : ℝ => ‖g x‖) ≤ 4 * A := by sorry
