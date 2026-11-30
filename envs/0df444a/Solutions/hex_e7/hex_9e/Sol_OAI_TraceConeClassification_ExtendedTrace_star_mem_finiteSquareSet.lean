-- Prove2me | solution 1 for OAI.TraceConeClassification.ExtendedTrace.star_mem_finiteSquareSet
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T14:25:46.387328+00:00
-- url     : https://prove2.me/submissions/0ff82f5f-cafe-4c7b-bbd0-a605b2ed5b21

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_a5.hex_ba.Def_TraceIdealTransportSupport

set_option autoImplicit false

namespace OAI

noncomputable section
open Filter Topology
open scoped NNReal ENNReal

namespace TraceConeClassification

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

namespace ExtendedTrace

variable (τ : ExtendedTrace A)

lemma star_mem_finiteSquareSet_oai {x : A} (hx : x ∈ τ.finiteSquareSet) :
    star x ∈ τ.finiteSquareSet := by
  change τ (Positive.starMul (star x)) < ∞
  have heq : Positive.starMul (star x) = Positive.mulStar x := by
    apply Subtype.ext
    simp [Positive.starMul, Positive.mulStar]
  rw [heq, ← τ.tracial]
  exact hx

end ExtendedTrace

end TraceConeClassification
end
end OAI

theorem solution : type_of% @OAI.TraceConeClassification.ExtendedTrace.star_mem_finiteSquareSet_oai := @OAI.TraceConeClassification.ExtendedTrace.star_mem_finiteSquareSet_oai
