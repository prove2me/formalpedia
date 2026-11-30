-- Prove2me | Theorems.hex_41.hex_17.Thm_GlobalTheory_RadCov_lowers_succ_le
-- name    : GlobalTheory.RadCov.lowers_succ_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:14:08.602228+00:00
-- url     : https://prove2.me/theorems/41174dbe-0257-53d5-8aa2-4a034c2d5c3f
-- title:
--   Rad Cov: lowers succ le
-- statement:
--   The Rad Cov construction uses the lowers succ le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LowersMulZero.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LowersMulZero.lean#L35-L40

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

theorem GlobalTheory.RadCov.lowers_succ_le {F : ℕ → Submodule R (Fin n → K)} (hF : Monotone F) (c : ℕ) :
    lowers F (c + 1) ≤ lowers F c := by sorry
