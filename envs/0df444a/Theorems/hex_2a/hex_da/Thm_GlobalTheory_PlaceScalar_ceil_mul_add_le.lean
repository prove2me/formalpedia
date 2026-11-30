-- Prove2me | Theorems.hex_2a.hex_da.Thm_GlobalTheory_PlaceScalar_ceil_mul_add_le
-- name    : GlobalTheory.PlaceScalar.ceil_mul_add_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:11:26.332336+00:00
-- url     : https://prove2.me/theorems/2ada1d3d-a7bd-598a-8c39-1e1adfd39d83
-- title:
--   Place Scalar: ceil mul add le
-- statement:
--   The Place Scalar construction uses the ceil mul add le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/WeightNormalizerAndExponentsOfWeightSum.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/WeightNormalizerAndExponentsOfWeightSum.lean#L9-L15

import Mathlib
import Definitions.hex_dd.hex_a6.Def_Development_AbelianVarietyTheory_Statements_ShortVectorBound_ScaledLatticesInSupLattices
import Definitions.hex_ce.hex_11.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_WeightNormalizerAndExponentsOfWeightSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PlaceScalar
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.L2.Pj GlobalTheory.PtTie GlobalTheory.PlaceTop

theorem GlobalTheory.PlaceScalar.ceil_mul_add_le (x y : ℝ) (k : ℕ) : ⌈(k : ℝ) * x + y⌉₊ ≤ k * ⌈x⌉₊ + ⌈y⌉₊ := by sorry
