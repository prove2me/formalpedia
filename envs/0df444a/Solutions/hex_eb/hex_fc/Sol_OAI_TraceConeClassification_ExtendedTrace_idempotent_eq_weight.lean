-- Prove2me | solution 1 for OAI.TraceConeClassification.ExtendedTrace.idempotent_eq_weight
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T14:49:41.269951+00:00
-- url     : https://prove2.me/submissions/b5fd6190-21ee-47de-8e18-461e9427baf3

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Definitions.hex_cf.hex_93.Def_TraceIdealTransportClosedIdeal
import Theorems.hex_dc.hex_4f.Thm_OAI_TraceConeClassification_closed_ideal_weight_exists
import Theorems.hex_cb.hex_ba.Thm_OAI_TraceConeClassification_ExtendedTrace_isClosed_finiteIdeal

set_option autoImplicit false

namespace OAI

theorem ite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h

noncomputable section
open Filter Topology Classical Unitization CStarAlgebra
open scoped NNReal ENNReal

namespace TraceConeClassification
universe u v
variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

namespace ExtendedTrace

section
variable (τ : ExtendedTrace A)

@[ext] theorem ext {τ σ : ExtendedTrace A} (h : ∀ a, τ a = σ a) : τ = σ := by
  cases τ
  cases σ
  congr
  exact funext h

@[simp] theorem add_apply (τ σ : ExtendedTrace A) (a : Positive A) :
    τ.add σ a = τ a + σ a := rfl

theorem idempotent_values {τ : ExtendedTrace A} (hτ : τ.add τ = τ) (a : Positive A) :
    τ a = 0 ∨ τ a = ∞ := by
  by_cases ha : τ a = ∞
  · exact Or.inr ha
  · left
    apply (ENNReal.add_right_inj ha).mp
    simpa only [add_apply, add_zero] using congrArg (fun σ : ExtendedTrace A => σ a) hτ

lemma positive_mem_finiteIdeal_of_finite (a : Positive A) (ha : τ a < ∞) :
    a.1 ∈ τ.finiteIdeal := by
  have hs : CFC.sqrt a.1 ∈ τ.finiteSquareAlgebra := by
    have heq : Positive.starMul (CFC.sqrt a.1) = a := by
      apply Subtype.ext
      dsimp [Positive.starMul]
      rw [(CFC.sqrt_nonneg a.1).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ a.2]
    change τ (Positive.starMul (CFC.sqrt a.1)) < ∞
    rwa [heq]
  have hm : CFC.sqrt a.1 * CFC.sqrt a.1 ∈ τ.finiteSquareAlgebra :=
    τ.finiteSquareAlgebra.mul_mem hs hs
  rw [CFC.sqrt_mul_sqrt_self _ a.2] at hm
  exact NonUnitalStarSubalgebra.le_topologicalClosure _ hm

lemma finite_positive_dense (a : Positive A) (ha : a.1 ∈ τ.finiteIdeal) :
    ∃ b : ℕ → Positive A, (∀ n, τ (b n) < ∞) ∧ Tendsto b atTop (𝓝 a) := by
  let : IsClosed (τ.finiteIdeal : Set A) := τ.isClosed_finiteIdeal
  have hs : CFC.sqrt a.1 ∈ τ.finiteIdeal := by
    rw [CFC.sqrt_eq_real_sqrt _ a.2]
    exact cfcₙ_mem (𝕜' := ℂ) Real.sqrt ha
  change CFC.sqrt a.1 ∈ closure (τ.finiteSquareAlgebra : Set A) at hs
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.mp hs
  refine ⟨fun n => Positive.starMul (x n), hx, ?_⟩
  have hc : Continuous (fun x : A => Positive.starMul x) := by
    unfold Positive.starMul
    fun_prop
  have heq : Positive.starMul (CFC.sqrt a.1) = a := by
    apply Subtype.ext
    dsimp [Positive.starMul]
    rw [(CFC.sqrt_nonneg a.1).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ a.2]
  simpa only [heq, Function.comp_def] using (hc.tendsto _).comp hlim

end

end ExtendedTrace

namespace ClosedIdeal

lemma weight_apply (I : ClosedIdeal A) (a : Positive A) :
    I.weight a = if a.1 ∈ I.1 then 0 else ∞ :=
  (closed_ideal_weight_exists I.1 I.2.1 I.2.2.1 I.2.2.2).choose_spec a

end ClosedIdeal

namespace ExtendedTrace

section
variable (τ : ExtendedTrace A)

theorem idempotent_zero_on_finIdeal {τ : ExtendedTrace A} (hτ : τ.add τ = τ)
    (a : Positive A) (ha : a.1 ∈ τ.finiteIdeal) : τ a = 0 := by
  obtain ⟨b, hb, ht⟩ := τ.finite_positive_dense a ha
  apply le_antisymm _ bot_le
  apply (τ.lowerSemicontinuous.isClosed_preimage 0).mem_of_tendsto ht
  apply Eventually.of_forall
  intro n
  have hzero : τ (b n) = 0 := (idempotent_values hτ (b n)).resolve_right (hb n).ne
  exact hzero.le

theorem idempotent_eq_weight_oai {τ : ExtendedTrace A} (hτ : τ.add τ = τ) :
    τ.finIdeal.weight = τ := by
  apply ext
  intro a
  rw [ClosedIdeal.weight_apply]
  change (if a.1 ∈ τ.finiteIdeal then 0 else ∞) = τ a
  by_cases ha : a.1 ∈ τ.finiteIdeal
  · rw [ite_eq_left ha, idempotent_zero_on_finIdeal hτ a ha]
  · rw [ite_eq_right ha]
    exact (eq_top_iff.mpr (not_lt.mp (fun hf => ha
      (τ.positive_mem_finiteIdeal_of_finite a hf)))).symm

end

end ExtendedTrace

end TraceConeClassification
end
end OAI

theorem solution : type_of% @OAI.TraceConeClassification.ExtendedTrace.idempotent_eq_weight_oai := @OAI.TraceConeClassification.ExtendedTrace.idempotent_eq_weight_oai
