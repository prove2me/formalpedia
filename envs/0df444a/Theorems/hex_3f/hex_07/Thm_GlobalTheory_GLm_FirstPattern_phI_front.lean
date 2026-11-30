-- Prove2me | Theorems.hex_3f.hex_07.Thm_GlobalTheory_GLm_FirstPattern_phI_front
-- name    : GlobalTheory.GLm.FirstPattern.phI_front
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:15:04.35553+00:00
-- url     : https://prove2.me/theorems/3f07c5f0-dc43-4bd1-9c4e-6454931c32c1
-- title:
--   First Pattern: ph I front
-- statement:
--   The First Pattern construction uses the ph I front property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TrFirstPattern.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TrFirstPattern.lean#L29-L32

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_c2.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsConjRenumber
import Definitions.hex_74.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TrFirstPattern
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.FirstPattern

theorem GlobalTheory.GLm.FirstPattern.phI_front (N k s : ℕ) (h : k + s ≤ N) (a b : Fin N) :
    phI k s 0 (front N k s h a) (front N k s h b) ↔ (a : ℕ) < b ∧ ¬ ((a : ℕ) < k ∧ (b : ℕ) = k) := by sorry
