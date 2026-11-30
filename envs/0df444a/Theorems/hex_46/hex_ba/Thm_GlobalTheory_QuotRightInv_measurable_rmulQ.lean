-- Prove2me | Theorems.hex_46.hex_ba.Thm_GlobalTheory_QuotRightInv_measurable_rmulQ
-- name    : GlobalTheory.QuotRightInv.measurable_rmulQ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:26:24.569546+00:00
-- url     : https://prove2.me/theorems/46ba9208-f4c5-5020-adfd-8581d51fc03d
-- title:
--   Quot Right Inv: measurable rmul Q
-- statement:
--   The Quot Right Inv construction uses the measurable rmul Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/QuotientMeasureRightInvariant.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/QuotientMeasureRightInvariant.lean#L18-L22

import Mathlib
import Definitions.hex_75.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormalisedCutoffStatement
import Definitions.hex_e5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuotientMeasureRightInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.QuotRightInv
open PI

theorem GlobalTheory.QuotRightInv.measurable_rmulQ {m : ℕ} (g : Matrix (Fin m) (Fin m) ℂ) : Measurable (rmulQ g) := by sorry
