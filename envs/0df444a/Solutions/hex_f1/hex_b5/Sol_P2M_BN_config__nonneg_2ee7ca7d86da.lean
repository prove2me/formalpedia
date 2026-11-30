-- Prove2me | solution 1 for P2M_BN_config__nonneg_2ee7ca7d86da
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:53:57.129813+00:00
-- url     : https://prove2.me/submissions/853f1fe2-4160-47c4-ab0e-62e8dccce1b6

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config

set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
namespace BN
theorem _root_.solution {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) : 0 ≤ configσ s :=
  sum_nonneg fun i _ => (hs i).le
end BN
