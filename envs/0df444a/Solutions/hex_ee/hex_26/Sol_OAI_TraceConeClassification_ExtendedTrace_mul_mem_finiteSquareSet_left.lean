-- Prove2me | solution 1 for OAI.TraceConeClassification.ExtendedTrace.mul_mem_finiteSquareSet_left
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T14:25:46.603195+00:00
-- url     : https://prove2.me/submissions/4c41e594-fb8c-4c8c-a2e6-bd323fdc9c34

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

lemma monotone : Monotone τ := by
  intro a b hab
  let c : Positive A := ⟨b.1 - a.1, sub_nonneg.mpr hab⟩
  have hac : Positive.add a c = b := Subtype.ext (add_sub_cancel _ _)
  calc
    τ a ≤ τ a + τ c := le_add_right le_rfl
    _ = τ b := by rw [← τ.map_add, hac]

lemma map_scale_all (r : ℝ≥0) (a : Positive A) :
    τ (Positive.scale r a) = (r : ℝ≥0∞) * τ a := by
  rcases eq_or_lt_of_le r.2 with h | h
  · have hr : r = 0 := NNReal.eq (by simpa using h.symm)
    subst r
    simpa [Positive.scale, Positive.zero] using τ.map_zero
  · exact τ.map_scale r h a

lemma mul_mem_finiteSquareSet_left_oai (x : A) {y : A} (hy : y ∈ τ.finiteSquareSet) :
    x * y ∈ τ.finiteSquareSet := by
  have hb : star (x * y) * (x * y) ≤ ‖star x * x‖ • (star y * y) := by
    simpa only [star_mul, mul_assoc] using
      (CStarAlgebra.star_left_conjugate_le_norm_smul (a := y) (b := star x * x))
  calc
    τ (Positive.starMul (x * y)) ≤
        τ (Positive.scale ‖star x * x‖₊ (Positive.starMul y)) := τ.monotone hb
    _ < ∞ := by
      rw [τ.map_scale_all]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top hy

end ExtendedTrace

end TraceConeClassification
end
end OAI

theorem solution : type_of% @OAI.TraceConeClassification.ExtendedTrace.mul_mem_finiteSquareSet_left_oai := @OAI.TraceConeClassification.ExtendedTrace.mul_mem_finiteSquareSet_left_oai
