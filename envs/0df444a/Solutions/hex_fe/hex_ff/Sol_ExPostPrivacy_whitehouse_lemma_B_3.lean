-- Prove2me | solution 1 for ExPostPrivacy.whitehouse_lemma_B_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:41:09.918354+00:00
-- url     : https://prove2.me/submissions/9491b237-640c-4d3a-9779-7ed7c7419506
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_0c.hex_99.Thm_ExPostPrivacy_fixed_bridge_residual
import Theorems.hex_3b.hex_03.Thm_ExPostPrivacy_continuous_mark_at_stop
open MeasureTheory ProbabilityTheory ExPostPrivacy
open scoped ENNReal NNReal

private theorem joint_residual {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    (X : ℝ≥0 → Ω → Vec d) (hmX : Measurable (Function.uncurry X)) (b : Vec d) :
    Measurable (Function.uncurry (fun t => residualArc X (fun _ => t) b)) := by
  apply measurable_pi_lambda
  intro u
  have h1 : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2) := hmX
  have h2 : Measurable (fun p : ℝ≥0 × Ω => X (p.1 + (1-p.1)*u.val) p.2) :=
    hmX.comp ((show Measurable (fun p : ℝ≥0 × Ω => p.1 + (1-p.1)*u.val) by
      fun_prop).prodMk measurable_snd)
  simp only [Function.uncurry, residualArc, interpolate, tailArc]
  fun_prop

private theorem continuous_residual {Ω : Type} {d : ℕ}
    (X : ℝ≥0 → Ω → Vec d) (w : Ω) (hc : Continuous (fun t => X t w)) (b : Vec d) :
    ContinuousOn (fun t => residualArc X (fun _ => t) b w) (Set.Iio 1) := by
  apply continuousOn_pi.mpr
  intro u
  have h1 : ContinuousOn (fun t : ℝ≥0 => (Real.sqrt (1 - (t : ℝ)))⁻¹) (Set.Iio 1) := by
    apply ContinuousOn.inv₀
    · fun_prop
    · intro t ht
      exact (Real.sqrt_pos.mpr (sub_pos.mpr (show (t : ℝ) < 1 from ht))).ne'
  have h2 : Continuous (fun t : ℝ≥0 => X (t+(1-t)*u.val) w) :=
    hc.comp (show Continuous (fun t : ℝ≥0 => t+(1-t)*u.val) by fun_prop)
  simp only [residualArc, interpolate, tailArc]
  have h3 : Continuous (fun t => (1 - (u.val : ℝ)) • X t w + (u.val : ℝ) • b) := by
    fun_prop
  exact h1.smul (h2.sub h3).continuousOn

theorem solution {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : ℝ≥0 → Ω → Vec d) (hB : VectorBM B μ)
    (A : Ω → Vec d) (hA : Measurable A) (b : Vec d)
    (hind : IndepFun A (fun w t => B t w) μ)
    (τ : Ω → ℝ≥0) (ht : bridgeStop (pinned 1 A b B) τ) (hlt : ∀ᵐ w ∂μ, τ w < 1) :
    let X := pinned 1 A b B
    let Z := pinned 1 (fun _ => 0) 0 B
    ∀ E : Set Ω, stoppedEvent X τ E → ∀ S : Set (UnitArc d), MeasurableSet S →
      μ (E ∩ (residualArc X τ b ⁻¹' S)) = μ E * (segmentLaw μ 1 Z) S := by
  intro X Z
  have hmB := hB.2.1
  have hm (s : ℝ≥0) : Measurable (B s) := hmB.comp (measurable_const.prodMk measurable_id)
  have hmX : Measurable (Function.uncurry X) := by
    change Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2)
    have hm' : Measurable (fun p : ℝ≥0 × Ω => B p.1 p.2) := hmB
    unfold X pinned interpolate
    fun_prop
  have hc : ∀ᵐ w ∂μ, Continuous (fun t => X t w) := by
    have ha : ∀ᵐ w ∂μ, ∀ i, Continuous (fun t => B t w i) :=
      ae_all_iff.mpr (fun i => (hB.2.2.1 i).cont)
    filter_upwards [ha] with w hw
    have hv : Continuous (fun t => B t w) := continuous_pi hw
    unfold X pinned interpolate
    fun_prop
  refine continuous_mark_at_stop μ hB.1 X (fun t => residualArc X (fun _ => t) b)
    (segmentLaw μ 1 Z) (joint_residual X hmX b) ?_ ?_ τ ht hlt
  · filter_upwards [hc] with w hw
    exact continuous_residual X w hw b
  · intro t ht'
    exact fixed_bridge_residual μ B hB A hA b hind t ht'
