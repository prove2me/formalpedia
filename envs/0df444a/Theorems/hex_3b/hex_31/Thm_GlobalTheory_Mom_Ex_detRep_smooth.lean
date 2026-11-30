-- Prove2me | Theorems.hex_3b.hex_31.Thm_GlobalTheory_Mom_Ex_detRep_smooth
-- name    : GlobalTheory.Mom.Ex.detRep_smooth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:47:56.358903+00:00
-- url     : https://prove2.me/theorems/3b31875d-67c8-4a97-abb9-e62c7e002471
-- title:
--   Ex: det Rep smooth
-- statement:
--   The Ex construction uses the det Rep smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SubsingletonIdxZero.lean#L239-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SubsingletonIdxZero.lean#L239-L244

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

theorem GlobalTheory.Mom.Ex.detRep_smooth (μ : Fin (2 * r + k + 1) → ℝ) (v : ℂ) :
    v ∈ smoothVecs (k := k) (r := r) (detRep k r μ).σ := by sorry
