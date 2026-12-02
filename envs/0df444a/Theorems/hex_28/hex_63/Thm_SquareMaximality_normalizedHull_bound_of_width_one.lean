-- Prove2me | Theorems.hex_28.hex_63.Thm_SquareMaximality_normalizedHull_bound_of_width_one
-- name    : SquareMaximality.normalizedHull_bound_of_width_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:10:16.195163+00:00
-- url     : https://prove2.me/theorems/2863e84c-293c-5691-92a5-81a113b5fd79
-- title:
--   Square Maximality: normalized Hull bound of width one
-- statement:
--   The normalized hull inequality is an equality in the one-column case.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Degenerate.lean#L180-L187
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Degenerate.lean#L180-L187

import Definitions.hex_f8.hex_39.Def_SquareMaximality_Normalization
import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SimpleGraph

theorem SquareMaximality.normalizedHull_bound_of_width_one
    (κ : ℝ) {S : Finset Point} {s : ℕ}
    (hHull : IsRectHull S 0 0 1 s)
    (hconn : (inducedGrid S).Connected) :
    Real.log (tau S : ℝ) - Real.log (tauRect 1 s : ℝ)
      ≤ -κ * ((rectangle 0 0 1 s \ S).card : ℝ) := by sorry
