-- Prove2me | solution 1 for OAI.TraceConeClassification.TraceConeEquiv.idealOrderIso_zeroIdeal
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T15:08:02.329843+00:00
-- url     : https://prove2.me/submissions/6d02b52b-97e3-4d51-9774-f8371aac4310

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_a8.hex_42.Def_TraceIdealTransportIdealOrderIso
import Definitions.hex_a5.hex_ba.Def_TraceIdealTransportSupport
import Definitions.hex_d0.hex_c8.Def_TraceIdealTransportFiniteIdeal
import Theorems.hex_cb.hex_f3.Thm_OAI_TraceConeClassification_ClosedIdeal_finiteIdeal_weight
import Theorems.hex_d4.hex_83.Thm_OAI_TraceConeClassification_closedIdealEquivOfAdditive_weight
import Theorems.hex_eb.hex_fc.Thm_OAI_TraceConeClassification_ExtendedTrace_idempotent_eq_weight

set_option autoImplicit false

namespace OAI

theorem ite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h

end OAI

namespace OAI

noncomputable section
open Filter Topology
open scoped NNReal ENNReal

namespace TraceConeClassification
universe u v
variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

namespace ExtendedTrace
section
variable (τ : ExtendedTrace A)

lemma monotone : Monotone τ := by
  intro a b hab
  let c : Positive A := ⟨b.1 - a.1, sub_nonneg.mpr hab⟩
  have hac : Positive.add a c = b := Subtype.ext (add_sub_cancel _ _)
  calc
    τ a ≤ τ a + τ c := le_add_right le_rfl
    _ = τ b := by rw [← τ.map_add, hac]

end
end ExtendedTrace

namespace Positive
section

lemma cut_le (a : Positive A) (ε : ℝ≥0) : cut a ε ≤ a := by
  change cfcₙ (fun t : ℝ => max (t - (ε : ℝ)) 0) a.1 ≤ a.1
  conv_rhs => rw [← cfcₙ_id ℝ a.1 a.2.isSelfAdjoint]
  refine cfcₙ_mono ?_ (by fun_prop) (by fun_prop) ?_ rfl
  · intro t ht
    exact max_le (sub_le_self _ ε.2) (quasispectrum_nonneg_of_nonneg a.1 a.2 t ht)
  · simp

lemma norm_cut_sub_le (a : Positive A) (ε : ℝ≥0) :
    ‖(cut a ε).1 - a.1‖ ≤ ε := by
  rw [norm_sub_rev]
  have heq : a.1 - (cut a ε).1 =
      cfcₙ (fun t : ℝ => t - max (t - (ε : ℝ)) 0) a.1 := by
    rw [cfcₙ_sub (fun t : ℝ => t) (fun t : ℝ => max (t - (ε : ℝ)) 0) a.1
      (by fun_prop) rfl (by fun_prop) (by simp)]
    simp only [cfcₙ_id' ℝ a.1 a.2.isSelfAdjoint, cut]
  rw [heq]
  apply norm_cfcₙ_le
  intro t ht
  have ht0 := quasispectrum_nonneg_of_nonneg a.1 a.2 t ht
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · have hm : max (t - (ε : ℝ)) 0 ≤ t := max_le (sub_le_self _ ε.2) ht0
    exact (neg_nonpos.mpr ε.2).trans (sub_nonneg.mpr hm)
  · have hm := le_max_left (t - (ε : ℝ)) 0
    linarith

lemma tendsto_cut_reciprocal (a : Positive A) :
    Tendsto (fun n : ℕ => cut a (1 / (n + 1))) atTop (𝓝 a) := by
  rw [tendsto_subtype_rng, tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) (fun _ => norm_cut_sub_le _ _)
  simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

end
end Positive

section
variable (A)

theorem trace_eq_iSup_positive_cuts (τ : ExtendedTrace A) (a : Positive A) :
    τ a = ⨆ (ε : ℝ≥0) (_ : 0 < ε), τ (Positive.cut a ε) := by
  apply le_antisymm
  · let c := ⨆ (ε : ℝ≥0) (_ : 0 < ε), τ (Positive.cut a ε)
    apply (τ.lowerSemicontinuous.isClosed_preimage c).mem_of_tendsto
        (Positive.tendsto_cut_reciprocal a)
    apply Filter.Eventually.of_forall
    intro n
    change τ (Positive.cut a (1 / (n + 1))) ≤ c
    exact le_iSup_of_le (1 / (n + 1)) (le_iSup_of_le (by positivity) le_rfl)
  · exact iSup_le fun ε => iSup_le fun _ => τ.monotone (Positive.cut_le a ε)

end
section

end
namespace Positive
section

end
end Positive

namespace ExtendedTrace
section

end
end ExtendedTrace

section

end
namespace ExtendedTrace
section

@[simp] lemma scale_apply (r : ℝ≥0) (τ : ExtendedTrace A) (a : Positive A) :
    τ.scale r a = (r : ℝ≥0∞) * τ a := rfl

end
end ExtendedTrace

end TraceConeClassification
end
end OAI

namespace OAI

noncomputable section
open Filter Topology Unitization CStarAlgebra
open scoped NNReal ENNReal

namespace TraceConeClassification
universe u v
variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

section

end
namespace ExtendedTrace
section
variable (τ : ExtendedTrace A)

end
end ExtendedTrace

section

end
end TraceConeClassification
end
end OAI

namespace OAI

noncomputable section
open Filter Topology Classical
open scoped NNReal ENNReal

namespace TraceConeClassification
universe u v
variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

namespace ExtendedTrace
section

@[ext] theorem ext {τ σ : ExtendedTrace A} (h : ∀ a, τ a = σ a) : τ = σ := by
  cases τ
  cases σ
  congr
  exact funext h

@[simp] theorem add_apply (τ σ : ExtendedTrace A) (a : Positive A) :
    τ.add σ a = τ a + σ a := rfl

@[simp] theorem zero_apply (a : Positive A) : (zero : ExtendedTrace A) a = 0 := rfl

end
end ExtendedTrace

namespace ClosedIdeal
section

lemma weight_injective : Function.Injective (weight : ClosedIdeal A → ExtendedTrace A) := by
  intro I J h
  apply Subtype.ext
  simpa only [finiteIdeal_weight] using congrArg ExtendedTrace.finiteIdeal h

end
end ClosedIdeal

namespace ExtendedTrace
section

end
end ExtendedTrace

section

theorem canonicalConvergence_unique {ι : Type*} (l : Filter ι) [l.NeBot]
    (f : ι → ExtendedTrace A) {τ σ : ExtendedTrace A}
    (hτ : CanonicalConvergence A l f τ) (hσ : CanonicalConvergence A l f σ) : τ = σ := by
  have hle {ρ κ : ExtendedTrace A} (hρ : CanonicalConvergence A l f ρ)
      (hκ : CanonicalConvergence A l f κ) (a : Positive A) : ρ a ≤ κ a := by
    rw [trace_eq_iSup_positive_cuts A ρ a]
    apply iSup_le
    intro ε
    apply iSup_le
    intro hε
    exact ((hρ (Positive.cut a ε) 1 (by norm_num)).2.trans liminf_le_limsup).trans
      (hκ a ε hε).1
  exact ExtendedTrace.ext fun a => le_antisymm (hle hτ hσ a) (hle hσ hτ a)

end
section
variable {B : Type v} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem canonicalConvergence_of_pointwise {ι : Type*} (l : Filter ι) [l.NeBot]
    (f : ι → ExtendedTrace A) (σ : ExtendedTrace A)
    (h : ∀ a, Tendsto (fun i => f i a) l (𝓝 (σ a))) :
    CanonicalConvergence A l f σ := by
  intro a ε hε
  exact ⟨(h (Positive.cut a ε)).limsup_eq.le.trans (σ.monotone (Positive.cut_le a ε)),
    (h a).liminf_eq.symm.le⟩

lemma canonicalConvergence_map_iff {ι κ : Type*} (l : Filter ι) (g : ι → κ)
    (f : κ → ExtendedTrace A) (σ : ExtendedTrace A) :
    CanonicalConvergence A (map g l) f σ ↔ CanonicalConvergence A l (f ∘ g) σ := by
  simp only [CanonicalConvergence, ← limsup_comp, ← liminf_comp, Function.comp_def]

lemma PreservesCanonicalConvergence.net {f : ExtendedTrace A → ExtendedTrace B}
    (hf : PreservesCanonicalConvergence f) {ι : Type*} (l : Filter ι)
    (g : ι → ExtendedTrace A) (σ : ExtendedTrace A)
    (h : CanonicalConvergence A l g σ) :
    CanonicalConvergence B l (f ∘ g) (f σ) := by
  apply (canonicalConvergence_map_iff l g f (f σ)).mp
  apply hf
  apply (canonicalConvergence_map_iff l g id σ).mpr
  exact h

end
namespace ExtendedTrace
section

lemma supportWeight_apply (τ : ExtendedTrace A) (a : Positive A) :
    τ.supportWeight a = if τ a = 0 then 0 else ∞ := rfl

lemma supportWeight_idempotent (τ : ExtendedTrace A) :
    τ.supportWeight.add τ.supportWeight = τ.supportWeight := by
  apply ext
  intro a
  rw [add_apply, supportWeight_apply]
  split <;> simp

lemma zeroIdeal_weight (τ : ExtendedTrace A) : τ.zeroIdeal.weight = τ.supportWeight :=
  idempotent_eq_weight τ.supportWeight_idempotent

theorem scale_infty_limit (τ : ExtendedTrace A) :
    CanonicalConvergence A atTop (fun r : ℝ≥0 => τ.scale r) τ.zeroIdeal.weight := by
  rw [zeroIdeal_weight]
  apply canonicalConvergence_of_pointwise
  intro a
  by_cases ha : τ a = 0
  · simpa only [scale_apply, supportWeight_apply, ha, ite_true, if_true, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ≥0 => (0 : ℝ≥0∞)) atTop (𝓝 0))
  · have ht : Tendsto (fun r : ℝ≥0 => (r : ℝ≥0∞)) atTop (𝓝 ∞) :=
      ENNReal.tendsto_coe_nhds_top.mpr tendsto_id
    have hm := ENNReal.Tendsto.mul_const ht (b := τ a) (Or.inl ENNReal.top_ne_zero)
    simpa only [scale_apply, supportWeight_apply, ite_eq_right ha, ENNReal.top_mul ha] using hm

lemma scale_zero (τ : ExtendedTrace A) : τ.scale 0 = zero := by
  apply ext
  intro a
  simp only [scale_apply, ENNReal.coe_zero, zero_mul, zero_apply]

end
end ExtendedTrace

namespace TraceConeEquiv
section
variable {B : Type v} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
variable (F : TraceConeEquiv A B)

lemma map_scale_all (r : ℝ≥0) (τ : ExtendedTrace A) :
    F.toEquiv (τ.scale r) = (F.toEquiv τ).scale r := by
  by_cases hr : r = 0
  · subst r
    rw [ExtendedTrace.scale_zero, ExtendedTrace.scale_zero, F.map_zero]
  · exact F.map_scale r (pos_iff_ne_zero.mpr hr) τ

lemma idealOrderIso_weight (I : ClosedIdeal A) :
    (F.idealOrderIso I).weight = F.toEquiv I.weight :=
  closedIdealEquivOfAdditive_weight F.toEquiv F.map_add I

theorem idealOrderIso_zeroIdeal_oai (τ : ExtendedTrace A) :
    F.idealOrderIso τ.zeroIdeal = (F.toEquiv τ).zeroIdeal := by
  apply ClosedIdeal.weight_injective
  rw [F.idealOrderIso_weight]
  have hc := F.continuous_toFun.net atTop
    (fun r : ℝ≥0 => τ.scale r) τ.zeroIdeal.weight τ.scale_infty_limit
  simp only [Function.comp_def, F.map_scale_all] at hc
  exact canonicalConvergence_unique _ _ hc (F.toEquiv τ).scale_infty_limit

end
end TraceConeEquiv

end TraceConeClassification
end
end OAI

theorem solution : type_of% @OAI.TraceConeClassification.TraceConeEquiv.idealOrderIso_zeroIdeal_oai := @OAI.TraceConeClassification.TraceConeEquiv.idealOrderIso_zeroIdeal_oai
