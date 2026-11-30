-- Prove2me | solution 1 for ThreeSum.LocalCoverBounds.localPrime_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T07:19:54.435142+00:00
-- url     : https://prove2.me/submissions/0d6ebe08-78e0-4b98-8bf2-17c305ec283a

import Definitions.hex_51.hex_73.Def_Submission_ThreeSum_LayerCounts
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Definitions.hex_1d.hex_44.Def_Submission_ThreeSum_LocalCoverBounds
import Theorems.hex_fd.hex_51.Thm_ThreeSum_LocalCoverBounds_localPrime_prime

set_option autoImplicit false
open ThreeSum ThreeSum.LocalCoverBounds
open scoped BigOperators
namespace ThreeSum.LocalCoverBounds
theorem _root_.solution (h : ℕ) : 0 < localPrime h := (localPrime_prime h).pos
end ThreeSum.LocalCoverBounds
