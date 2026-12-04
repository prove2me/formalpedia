-- Prove2me | Theorems.hex_40.hex_ff.Thm_GlobalTheory_JSW_norm_entry_le_htGL
-- name    : GlobalTheory.JSW.norm_entry_le_htGL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:50:08.389719+00:00
-- url     : https://prove2.me/theorems/40ff9383-69c0-5a52-9b66-157330a34fec
-- title:
--   JSW: norm entry le ht GL
-- statement:
--   The JSW construction uses the norm entry le ht GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableToGLEntry.lean#L91-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableToGLEntry.lean#L91-L99

import Mathlib
import Definitions.hex_84.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MirSet
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_b0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableToGLEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped FourierTransform
open GlobalTheory GlobalTheory.JSW
variable {n : ℕ}

theorem GlobalTheory.JSW.norm_entry_le_htGL (g : GL (Fin n) ℂ) (i j : Fin n) : ‖(g : Matrix (Fin n) (Fin n) ℂ) i j‖ ≤ htGL g := by sorry
