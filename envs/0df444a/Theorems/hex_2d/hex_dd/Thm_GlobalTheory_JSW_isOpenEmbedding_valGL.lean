-- Prove2me | Theorems.hex_2d.hex_dd.Thm_GlobalTheory_JSW_isOpenEmbedding_valGL
-- name    : GlobalTheory.JSW.isOpenEmbedding_valGL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:06.472326+00:00
-- url     : https://prove2.me/theorems/2dddbc6c-6a93-5938-8dd7-daefb2222e83
-- title:
--   JSW: is Open Embedding val GL
-- statement:
--   The JSW construction uses the is Open Embedding val GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableToGLEntry.lean#L108-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableToGLEntry.lean#L108-L110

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

theorem GlobalTheory.JSW.isOpenEmbedding_valGL :
    Topology.IsOpenEmbedding (fun g : GL (Fin n) ℂ => fun i j => (g : Matrix (Fin n) (Fin n) ℂ) i j) := by sorry
