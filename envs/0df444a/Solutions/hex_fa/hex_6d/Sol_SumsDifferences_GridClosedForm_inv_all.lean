-- Prove2me | solution 1 for SumsDifferences.GridClosedForm.inv_all
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:40:20.590385+00:00
-- url     : https://prove2.me/submissions/ae5b85e4-4d87-4abe-8bed-f145626727d9

module
public import Mathlib
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Theorems.hex_60.hex_e6.Thm_SumsDifferences_GridClosedForm_inv_step
public import Theorems.hex_c3.hex_10.Thm_SumsDifferences_GridClosedForm_inv_base

set_option autoImplicit true
@[expose] public section
public section
open Real
open SumsDifferences
open SumsDifferences.GridClosedForm
variable {h : ℕ → ℕ → ℝ} {L S : ℝ}
  (hsym : ∀ i j, h i j = h j i)
  (hcx : ∀ i j, h (i + 2) j + h i j ≤ 2 * h (i + 1) j)
  (hlk : ∀ j, L + h 0 j ≤ h 1 j + h 0 (j + 1))
variable (hs : h 1 1 ≤ S)
  (hstar : 22882 * L ≤ 5820 * S + 8694 * h 1 1 + 23290 * h 0 1 + 1370 * h 0 2)
include hsym hcx hlk hs hstar
namespace SumsDifferences.GridClosedForm
theorem _root_.solution (m : ℕ) :
    (Nin - Z (m + 2)) * L ≤ Lam * S + (Z (m + 1) - Z (m + 2)) * h 0 (m + 3)
      - Z (m + 1) * h (m + 2) (m + 3) := by
  induction m with
  | zero => simpa using inv_base hsym hcx hlk hs hstar
  | succ m ih => exact inv_step hsym hcx hlk m ih
end SumsDifferences.GridClosedForm
