-- Prove2me | solution 1 for OAI.TraceConeClassification.ExtendedTrace.add_mem_finiteSquareSet
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T14:25:46.717912+00:00
-- url     : https://prove2.me/submissions/db6869f3-af9e-43c7-9299-a3532579d733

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

lemma add_mem_finiteSquareSet_oai {x y : A}
    (hx : x ∈ τ.finiteSquareSet) (hy : y ∈ τ.finiteSquareSet) :
    x + y ∈ τ.finiteSquareSet := by
  have hb : star (x + y) * (x + y) ≤ (2 : ℝ) • (star x * x + star y * y) := by
    apply sub_nonneg.mp
    convert star_mul_self_nonneg (x - y) using 1
    all_goals try with_reducible_and_instances rfl
    simp only [two_smul, star_add, star_sub, mul_add, add_mul, mul_sub, sub_mul]
    noncomm_ring
  calc
    τ (Positive.starMul (x + y)) ≤
        τ (Positive.scale 2 (Positive.add (Positive.starMul x) (Positive.starMul y))) :=
      τ.monotone hb
    _ < ∞ := by
      rw [τ.map_scale_all, τ.map_add]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.mpr ⟨hx, hy⟩)

end ExtendedTrace

end TraceConeClassification
end
end OAI

theorem solution : type_of% @OAI.TraceConeClassification.ExtendedTrace.add_mem_finiteSquareSet_oai := @OAI.TraceConeClassification.ExtendedTrace.add_mem_finiteSquareSet_oai
