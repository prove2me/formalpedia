-- Prove2me | Theorems.hex_18.hex_aa.Thm_GlobalTheory_UpperGrowth_qsum_norm_le
-- name    : GlobalTheory.UpperGrowth.qsum_norm_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:30:12.502594+00:00
-- url     : https://prove2.me/theorems/18aa67c8-c411-57a5-a04b-55cfb4773035
-- title:
--   Upper Growth: qsum norm le
-- statement:
--   The Upper Growth construction uses the qsum norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ImaginaryPeriodLowerBoundLog.lean#L133-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ImaginaryPeriodLowerBoundLog.lean#L133-L143

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_3c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialGrowthUpperHalfLog
import Definitions.hex_9c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImaginaryPeriodLowerBoundLog
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ShFam.Hor
open scoped Topology
open GlobalTheory GlobalTheory.UpperGrowth
open Complex

theorem GlobalTheory.UpperGrowth.qsum_norm_le {d : ℕ} (A : Fin d → Fin d → ℂ) (u : Fin d → ℝ) (hu : ‖u‖ ≤ 1) :
    ‖∑ i, ∑ j, (u i : ℂ) * A i j * (u j : ℂ)‖ ≤ ∑ i, ∑ j, ‖A i j‖ := by sorry
