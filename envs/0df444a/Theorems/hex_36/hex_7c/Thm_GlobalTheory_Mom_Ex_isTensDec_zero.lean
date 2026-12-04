-- Prove2me | Theorems.hex_36.hex_7c.Thm_GlobalTheory_Mom_Ex_isTensDec_zero
-- name    : GlobalTheory.Mom.Ex.isTensDec_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:46:32.128265+00:00
-- url     : https://prove2.me/theorems/367c9bd3-4582-4351-88bd-d1e23f8f0963
-- title:
--   Ex: is Tens Dec zero
-- statement:
--   The Ex construction uses the is Tens Dec zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SubsingletonIdxZero.lean#L340-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SubsingletonIdxZero.lean#L340-L358

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_a8.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SubsingletonIdxZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Mom
attribute [instance] HRep.nG HRep.iP
variable {k r : ℕ}
open GlobalTheory.Mom.Ex
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
attribute [local instance] subsingleton_idx_top
attribute [local instance] subsingleton_idx_zero

theorem GlobalTheory.Mom.Ex.isTensDec_zero (A : HRep k r) (dual : Bool) (P : Mat k r) (μ : Fin (2 * r + k + 1) → ℝ) :
    IsTensDec (fun _ => A) dual P 0 μ (fun _ y _ => y) (fun I x => x I) := by sorry
