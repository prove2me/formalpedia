-- Prove2me | Theorems.hex_0e.hex_78.Thm_SquareMaximality_Rectangle_AnalyticInputs_log_telescope
-- name    : SquareMaximality.Rectangle.AnalyticInputs.log_telescope
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:05:21.545283+00:00
-- url     : https://prove2.me/theorems/0e786979-0579-5abf-b4f5-7cd0c61a922c
-- title:
--   Analytic Inputs: log telescope
-- statement:
--   Telescoping equation `rectangular-increment` over `[t,u)`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Reduction.lean#L96-L117
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Reduction.lean#L96-L117

import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_04.hex_f5.Def_SquareMaximality_Rectangle_Reduction
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle
open SquareMaximality.Rectangle.AnalyticInputs
variable {κ : ℝ} (h : AnalyticInputs κ)

theorem SquareMaximality.Rectangle.AnalyticInputs.log_telescope {a t u : ℕ} (ha : 0 < a) (ht : 0 < t) (htu : t ≤ u) :
    Real.log (tauRect a u : ℝ) - Real.log (tauRect a t : ℝ) =
      ((u - t : ℕ) : ℝ) * h.C a + residualSum h.residual a t u := by sorry
