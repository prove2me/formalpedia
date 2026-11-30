-- Prove2me | Theorems.hex_01.hex_07.Thm_GlobalTheory_Core_Rk_RKPsi_htPsi_le
-- name    : GlobalTheory.Core.Rk.RKPsi.htPsi_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:20:55.243466+00:00
-- url     : https://prove2.me/theorems/0107964e-bf1a-5455-8af9-a3efebba32b7
-- title:
--   RKPsi: ht Psi le
-- statement:
--   The RKPsi construction uses the ht Psi le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/HtPsiLeIffExists.lean#L85-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/HtPsiLeIffExists.lean#L85-L86

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_a3.hex_66.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HtPsiLeIffExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open NumberField Formalism.BasicNotions
variable (D : D7) (u : D.what₂.Word)

theorem GlobalTheory.Core.Rk.RKPsi.htPsi_le (h : RKPsi D u) {t : ℝ} (ht : HtPsiLe D u t) : htPsi D u ≤ t := by sorry
