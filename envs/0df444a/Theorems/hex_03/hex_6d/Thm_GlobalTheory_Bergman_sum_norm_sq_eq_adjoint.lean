-- Prove2me | Theorems.hex_03.hex_6d.Thm_GlobalTheory_Bergman_sum_norm_sq_eq_adjoint
-- name    : GlobalTheory.Bergman.sum_norm_sq_eq_adjoint
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:42:48.177316+00:00
-- url     : https://prove2.me/theorems/036d74d2-ab58-40a0-be92-e92088154342
-- title:
--   Bergman: sum norm sq eq adjoint
-- statement:
--   The Bergman construction uses the sum norm sq eq adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/FiniteAndFinrankLeOfPointwise.lean#L47-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/FiniteAndFinrankLeOfPointwise.lean#L47-L56

import Mathlib
import Definitions.hex_10.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FiniteAndFinrankLeOfPointwise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Module
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.Bergman
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem GlobalTheory.Bergman.sum_norm_sq_eq_adjoint [FiniteDimensional ℂ V] [FiniteDimensional ℂ E]
    (b : OrthonormalBasis ι ℂ V) (e : OrthonormalBasis κ ℂ E) (l : V →ₗ[ℂ] E) :
    ∑ i, ‖l (b i)‖ ^ 2 = ∑ k, ‖LinearMap.adjoint l (e k)‖ ^ 2 := by sorry
