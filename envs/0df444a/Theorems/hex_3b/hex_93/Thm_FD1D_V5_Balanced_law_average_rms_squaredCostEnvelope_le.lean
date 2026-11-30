-- Prove2me | Theorems.hex_3b.hex_93.Thm_FD1D_V5_Balanced_law_average_rms_squaredCostEnvelope_le
-- name    : FD1D.V5.Balanced.law_average_rms_squaredCostEnvelope_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:51:22.4431+00:00
-- url     : https://prove2.me/theorems/3b93c7db-0517-4cbe-b942-561d7716faa3
-- title:
--   Balanced: law average rms squared Cost Envelope le
-- statement:
--   Count-envelope RMS bound from the balanced maximizer law.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Balanced.lean#L328-L366
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Balanced.lean#L328-L366

import Definitions.hex_66.hex_0a.Def_FD1D_V5_CostBounds
import Definitions.hex_a6.hex_38.Def_FD1D_V5_Balanced
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Balanced
noncomputable section
open scoped BigOperators
variable {L m : ℕ}

theorem FD1D.V5.Balanced.law_average_rms_squaredCostEnvelope_le
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (haL : 2000 * (L : ℝ) ≤ a)
    (T : ℕ) (hT : 0 < T) :
    Real.sqrt
        ((∑ t ∈ Finset.range T,
          ((Dynamics.kernel a ha hm).iterate t (law L m a)).expect
            (Transport.stateSquaredCostEnvelope a)) / (T : ℝ)) ≤
      dyadicCellWidth L +
        Real.sqrt ((1 / 12) *
          (501 * a ^ 2 / (m : ℝ) ^ 2)) := by sorry
