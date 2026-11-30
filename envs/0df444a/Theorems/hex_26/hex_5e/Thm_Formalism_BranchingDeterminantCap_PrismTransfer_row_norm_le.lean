-- Prove2me | Theorems.hex_26.hex_5e.Thm_Formalism_BranchingDeterminantCap_PrismTransfer_row_norm_le
-- name    : Formalism.BranchingDeterminantCap.PrismTransfer.row_norm_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T10:19:42.067802+00:00
-- url     : https://prove2.me/theorems/265eee28-d520-4c16-bf95-2d8c688d51f6
-- title:
--   Prism Transfer: row norm le
-- statement:
--   The Prism Transfer construction uses the row norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/BranchSandwichDivisors/BranchIsometryProofs/Transfer.lean#L114-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/BranchSandwichDivisors/BranchIsometryProofs/Transfer.lean#L114-L145

import Mathlib
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_b5.hex_e2.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_TransferMean
import Definitions.hex_ba.hex_2e.Def_Formalism_MeanHeightDescent_AverageDegreeBounds_GoodBadCut
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_07.hex_41.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Transfer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
open scoped Matrix
noncomputable section
open Formalism Formalism.BranchingDeterminantCap
open Formalism.HN
open PrismTransfer
open Formalism.BranchingDeterminantCap.PrismTransfer
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Formalism.BranchingDeterminantCap.PrismTransfer.row_norm_le {n : ℕ} (M : Fin n → Matrix ι ι ℂ) (c : ℝ) (hc : 0 ≤ c)
    (hM : ∀ i, ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (M i))‖ ≤ 1)
    (R : Matrix ι (Σ _ : Fin n, ι) ℂ) (hR : ∀ k p, R k p = (c : ℂ) * M p.1 k p.2) :
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin R)‖ ≤ c * Real.sqrt n := by sorry
