-- Prove2me | Theorems.hex_3c.hex_c1.Thm_SquareMaximality_Rectangle_AnalyticInputs_square_growth_le
-- name    : SquareMaximality.Rectangle.AnalyticInputs.square_growth_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:05:30.156154+00:00
-- url     : https://prove2.me/theorems/3cc1ab38-39c1-5fd3-af2e-6aadf1c08421
-- title:
--   Analytic Inputs: square growth le
-- statement:
--   Non-strict telescoped square growth.  Every nontrivial instance is in fact strict;
--   the separate strict lemma below records that endpoint.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Reduction.lean#L232-L251
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Reduction.lean#L232-L251

import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_04.hex_f5.Def_SquareMaximality_Rectangle_Reduction
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle
open SquareMaximality.Rectangle.AnalyticInputs
variable {κ : ℝ} (h : AnalyticInputs κ)

theorem SquareMaximality.Rectangle.AnalyticInputs.square_growth_le (h : AnalyticInputs κ) {n r : ℕ} (hn : 0 < n) (hnr : n ≤ r) :
    Real.log (tauRect r r : ℝ) - Real.log (tauRect n n : ℝ) ≤
      κ * ((r : ℝ) ^ 2 - (n : ℝ) ^ 2) := by sorry
