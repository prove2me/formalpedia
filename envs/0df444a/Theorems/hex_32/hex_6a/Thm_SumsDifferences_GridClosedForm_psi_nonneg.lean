-- Prove2me | Theorems.hex_32.hex_6a.Thm_SumsDifferences_GridClosedForm_psi_nonneg
-- name    : SumsDifferences.GridClosedForm.psi_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:15.165666+00:00
-- url     : https://prove2.me/theorems/326a7f8b-6280-4ced-89bb-8e58b2bd7338
-- title:
--   Grid Closed Form: psi nonneg
-- statement:
--   The row inequality of Lemma 6.3: `w_{m+1} τ_{m+2}(f) ≤ w_{m+2} τ_{m+4}(f)` for concave `f`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaGridClosedForm.lean#L209-L216
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaGridClosedForm.lean#L209-L216

module
public import Mathlib
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
set_option autoImplicit true
@[expose] public section
public section
open Real
open SumsDifferences
open SumsDifferences.GridClosedForm
variable {f : ℕ → ℝ} (hf : ∀ k, f (k + 2) + f k ≤ 2 * f (k + 1))
include hf

theorem SumsDifferences.GridClosedForm.psi_nonneg (m : ℕ) : Z (m + 1) * tau f (m + 2) ≤ Z (m + 2) * tau f (m + 4) := by sorry
