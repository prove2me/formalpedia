-- Prove2me | Theorems.hex_46.hex_7c.Thm_GlobalTheory_CokerL_Tconn_N_lpow
-- name    : GlobalTheory.CokerL.Tconn.N_lpow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:32:43.352687+00:00
-- url     : https://prove2.me/theorems/467cce86-25a9-4346-8330-733605be5fb2
-- title:
--   Tconn: N lpow
-- statement:
--   The Tconn construction uses the N lpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EulerDerivationPreservesBreuilKisinSumSubmodule.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EulerDerivationPreservesBreuilKisinSumSubmodule.lean#L15-L16

import Mathlib
import Definitions.hex_f2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiagScaleApply
import Definitions.hex_eb.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerDerivationPreservesBreuilKisinSumSubmodule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.CokerL GlobalTheory.CokerL.Tconn

theorem GlobalTheory.CokerL.Tconn.N_lpow {K : Type} [NormedField K] (l b : ℕ) : N K ((l : K⟦X⟧) ^ b) = 0 := by sorry
