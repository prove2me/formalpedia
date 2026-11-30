-- Prove2me | Theorems.hex_34.hex_ef.Thm_GlobalTheory_LeafRestExamples_abs_truncZero_le
-- name    : GlobalTheory.LeafRestExamples.abs_truncZero_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:36:55.690076+00:00
-- url     : https://prove2.me/theorems/34ef9c3b-05f4-4ae2-a2d3-962c47fadeef
-- title:
--   Leaf Rest Examples: abs trunc Zero le
-- statement:
--   The Leaf Rest Examples construction uses the abs trunc Zero le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/LeafHypothesesConst.lean#L56-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/LeafHypothesesConst.lean#L56-L74

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_7e.hex_67.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_LeafHypothesesConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Finset
open Formalism.DivisionValues (vw lw)
open Formalism.PairingDivisionLocalBalance (Pl wt HtLe meanInf)
open Formalism.L2.Indef Formalism.L2.Indef.Tree
noncomputable section
open GlobalTheory GlobalTheory.LeafRestExamples
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K}

theorem GlobalTheory.LeafRestExamples.abs_truncZero_le (y : ℝ) (a : ℤ) :
    |(truncZero y : ℝ)| ≤ |y| ∧ |((a + truncZero y : ℤ) : ℝ)| ≤ |(a : ℝ) + y| + |y| := by sorry
