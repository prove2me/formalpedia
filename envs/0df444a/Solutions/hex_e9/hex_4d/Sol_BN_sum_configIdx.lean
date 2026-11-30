-- Prove2me | solution 1 for BN.sum_configIdx
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:10:58.131476+00:00
-- url     : https://prove2.me/submissions/5abda585-6240-482f-bdc9-3ff6bde11c72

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
theorem _root_.solution (f : ConfigIdx k p → ℝ) :
    ∑ α, f α =
      f idxZ0 + ∑ i : Fin k, f (idxZ i) + ∑ j : Fin p, f (idxY j) := by
  rw [Fintype.sum_equiv (configIdxEquiv k p) f
    (fun x => f ((configIdxEquiv k p).symm x))
    (fun α => congrArg f ((configIdxEquiv k p).symm_apply_apply α).symm)]
  rw [Fintype.sum_sum_type, Fintype.sum_option]
  rfl
end BN
