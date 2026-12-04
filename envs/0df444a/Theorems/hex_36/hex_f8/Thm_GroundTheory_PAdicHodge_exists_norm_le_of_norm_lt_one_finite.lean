-- Prove2me | Theorems.hex_36.hex_f8.Thm_GroundTheory_PAdicHodge_exists_norm_le_of_norm_lt_one_finite
-- name    : GroundTheory.PAdicHodge.exists_norm_le_of_norm_lt_one_finite
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:58:51.820483+00:00
-- url     : https://prove2.me/theorems/36f85df8-6118-5caf-b18f-59792fa11f79
-- title:
--   PAdic Hodge: exists norm le of norm lt one finite
-- statement:
--   The PAdic Hodge construction uses the exists norm le of norm lt one finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsNormLeOfNormLtOneFinite.lean#L17-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsNormLeOfNormLtOneFinite.lean#L17-L54

import Mathlib
import Definitions.hex_2d.hex_07.Def_GroundTheory_PAdicHodge_WAKummerLog
import Definitions.hex_ed.hex_e4.Def_GroundTheory_PAdicHodge_BCrisRegularFinal
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Definitions.hex_66.hex_0c.Def_GroundTheory_PAdicHodge_AxLemma
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Definitions.hex_5c.hex_44.Def_GroundTheory_PAdicHodge_ExistsNormLeOfNormLtOneFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [hp : Fact p.Prime]

theorem GroundTheory.PAdicHodge.exists_norm_le_of_norm_lt_one_finite (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] K] : ∃ δ : ℝ, δ < 1 ∧ ∀ y ∈ K, ‖y‖ < 1 → ‖y‖ ≤ δ := by sorry
