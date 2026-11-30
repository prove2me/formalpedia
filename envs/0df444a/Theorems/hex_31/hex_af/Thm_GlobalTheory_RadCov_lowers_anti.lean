-- Prove2me | Theorems.hex_31.hex_af.Thm_GlobalTheory_RadCov_lowers_anti
-- name    : GlobalTheory.RadCov.lowers_anti
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:26:37.52608+00:00
-- url     : https://prove2.me/theorems/31affe72-d273-58f9-92c7-44a1946ea0c0
-- title:
--   Rad Cov: lowers anti
-- statement:
--   The Rad Cov construction uses the lowers anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LowersMulZero.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LowersMulZero.lean#L42-L43

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.RadCov
variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K] {n : ℕ}

theorem GlobalTheory.RadCov.lowers_anti {F : ℕ → Submodule R (Fin n → K)} (hF : Monotone F) : Antitone (lowers F) := by sorry
