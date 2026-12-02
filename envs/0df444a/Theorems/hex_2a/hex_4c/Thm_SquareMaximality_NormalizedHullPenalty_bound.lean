-- Prove2me | Theorems.hex_2a.hex_4c.Thm_SquareMaximality_NormalizedHullPenalty_bound
-- name    : SquareMaximality.NormalizedHullPenalty.bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:01:54.199705+00:00
-- url     : https://prove2.me/theorems/2a4c3094-24cc-54b6-b952-8626247cda88
-- title:
--   Normalized Hull Penalty: bound
-- statement:
--   The origin-normalized hull estimate applies at an arbitrary base point
--   by translating the entire finite set to the origin.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Penalties.lean#L77-L87
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Penalties.lean#L77-L87

import Definitions.hex_f8.hex_39.Def_SquareMaximality_Normalization
import Definitions.hex_77.hex_ca.Def_SquareMaximality_Constants
import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.NormalizedHullPenalty.bound
    {κ : ℝ} (h : NormalizedHullPenalty κ)
    ⦃S : Finset Point⦄ ⦃a b : ℤ⦄ ⦃r s : ℕ⦄
    (hconn : (inducedGrid S).Connected) (hHull : IsRectHull S a b r s) :
    Real.log (tau S : ℝ) - Real.log (tauRect r s : ℝ)
      ≤ -κ * ((rectangle a b r s \ S).card : ℝ) := by sorry
