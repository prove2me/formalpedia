-- Prove2me | solution 1 for GlobalTheory.T.exists_schwartz_heisenbergOperatorDerivative
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:35:14.887687+00:00
-- url     : https://prove2.me/submissions/8702131c-e934-4239-96c2-43a405d7a1e7

import Mathlib
import Definitions.hex_c0.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSchwartzHeisenbergOperatorDerivative
import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_76.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSchwartzHeisenbergOperatorDerivativeStatement
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_dHeis_schwartz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000
theorem solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (w : V × V) (f : SchwartzMap V ℂ),
    ∃ g : SchwartzMap V ℂ, ∀ x, g x = GlobalTheory.GaussLine.dHeis β w ⇑f x := by
  first | exact @GlobalTheory.dHeis_schwartz | exact GlobalTheory.dHeis_schwartz | (intros; apply GlobalTheory.dHeis_schwartz <;> assumption)
