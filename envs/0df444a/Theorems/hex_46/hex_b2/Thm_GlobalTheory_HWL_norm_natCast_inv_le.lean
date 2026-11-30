-- Prove2me | Theorems.hex_46.hex_b2.Thm_GlobalTheory_HWL_norm_natCast_inv_le
-- name    : GlobalTheory.HWL.norm_natCast_inv_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:29:29.62913+00:00
-- url     : https://prove2.me/theorems/46b231ed-5966-4941-97bf-423870ab4ed3
-- title:
--   HWL: norm nat Cast inv le
-- statement:
--   The HWL construction uses the norm nat Cast inv le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceFinExt.lean#L318-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceFinExt.lean#L318-L325

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries Filter Disc
variable {l : ℕ} [Fact l.Prime] {LL : FinExt l}

theorem GlobalTheory.HWL.norm_natCast_inv_le (LL : FinExt l) (m : ℕ) : ‖(m : ↥LL.1)⁻¹‖ ≤ m := by sorry
