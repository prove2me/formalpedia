-- Prove2me | Theorems.hex_45.hex_34.Thm_GlobalTheory_BK_eq_zero_of_norm_le_pow_of_lt_one
-- name    : GlobalTheory.BK.eq_zero_of_norm_le_pow_of_lt_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:06:51.920885+00:00
-- url     : https://prove2.me/theorems/453462e7-6e6a-5117-be23-e1c29632d3c4
-- title:
--   BK: eq zero of norm le pow of lt one
-- statement:
--   The BK construction uses the eq zero of norm le pow of lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAdicCompleteTwistedInvariantLattice.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAdicCompleteTwistedInvariantLattice.lean#L33-L35

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_a8.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAdicCompleteTwistedInvariantLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BK
open PowerSeries Filter Topology
variable {K : Type} [NormedField K]

theorem GlobalTheory.BK.eq_zero_of_norm_le_pow_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) {x : K}
    (h : ∀ n, ‖x‖ ≤ r ^ n) : x = 0 := by sorry
