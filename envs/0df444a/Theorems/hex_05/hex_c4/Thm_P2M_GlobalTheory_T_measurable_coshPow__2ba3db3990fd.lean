-- Prove2me | Theorems.hex_05.hex_c4.Thm_P2M_GlobalTheory_T_measurable_coshPow__2ba3db3990fd
-- name    : P2M_GlobalTheory_T_measurable_coshPow__2ba3db3990fd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:08:51.671576+00:00
-- url     : https://prove2.me/theorems/05c4bfc7-9001-40b3-9d89-f4ce535d3efe
-- title:
--   P2 M Global Theory T measurable cosh Pow  2ba3db3990fd: P2 M Global Theory T measurable cosh Pow  2ba3db3990fd
-- statement:
--   The P2 M Global Theory T measurable cosh Pow  2ba3db3990fd construction uses the P2 M Global Theory T measurable cosh Pow  2ba3db3990fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableCoshPowStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableCoshPowStatement.lean#L6-L7

import Mathlib
import Definitions.hex_46.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableCoshPow
import Definitions.hex_cb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StarMulOfMemKc
import Definitions.hex_1b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableCoshPowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower GlobalTheory.CartanInt Matrix MeasureTheory
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_measurable_coshPow__2ba3db3990fd : ∀ (p q : ℕ) (c : ℝ), Measurable (coshPow c : UpqT p q → ℝ) := by sorry

alias «GlobalTheory».«T».«measurable_coshPow'» := P2M_GlobalTheory_T_measurable_coshPow__2ba3db3990fd
