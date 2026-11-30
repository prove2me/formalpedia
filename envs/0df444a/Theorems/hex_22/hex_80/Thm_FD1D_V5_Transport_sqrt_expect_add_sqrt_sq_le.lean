-- Prove2me | Theorems.hex_22.hex_80.Thm_FD1D_V5_Transport_sqrt_expect_add_sqrt_sq_le
-- name    : FD1D.V5.Transport.sqrt_expect_add_sqrt_sq_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:28:53.348603+00:00
-- url     : https://prove2.me/theorems/22800ef7-18b4-5fb7-8667-9d3f8532fae4
-- title:
--   Transport: sqrt expect add sqrt sq le
-- statement:
--   Finite-law Minkowski/Jensen inequality for a deterministic error plus a
--   state-dependent nonnegative squared error.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/SquaredCost.lean#L241-L280
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/SquaredCost.lean#L241-L280

import Definitions.hex_66.hex_7b.Def_FD1D_V5_QuantileSquared
import Definitions.hex_13.hex_0a.Def_FD1D_V5_SquaredCost
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Transport
noncomputable section
open scoped BigOperators
open Set MeasureTheory
variable {L m : ℕ}

theorem FD1D.V5.Transport.sqrt_expect_add_sqrt_sq_le
    {Omega : Type*} [Fintype Omega]
    (mu : FiniteLaw Omega) (w : ℝ) (hw : 0 ≤ w)
    (H : Omega → ℝ) (hH : ∀ omega, 0 ≤ H omega) :
    Real.sqrt (mu.expect (fun omega =>
        (w + Real.sqrt (H omega)) ^ 2)) ≤
      w + Real.sqrt (mu.expect H) := by sorry
