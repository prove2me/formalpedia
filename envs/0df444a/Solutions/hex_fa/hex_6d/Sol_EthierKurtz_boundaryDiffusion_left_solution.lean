-- Prove2me | solution 1 for EthierKurtz.boundaryDiffusion_left_solution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:12:52.431269+00:00
-- url     : https://prove2.me/submissions/cb8df017-70c2-4c0d-8a31-12d3ec3645ce

import Definitions.hex_fe.hex_73.Def_EthierKurtz_diffusionBoundaryTests
import Theorems.hex_2c.hex_bb.Thm_EthierKurtz_boundaryDiffusion_right_solution
import Theorems.hex_50.hex_61.Thm_EthierKurtz_boundaryDiffusionGraph_reflect

open Filter MeasureTheory
open scoped Topology ENNReal

namespace EKLeft

lemma tendsto_neg_FF (r₀ r₁ e : EReal) :
    Tendsto (fun x : ℝ => -x)
      (Filter.comap (fun x : ℝ => (x : EReal)) (𝓝[Set.Ioo (-r₁) (-r₀)] (-e)))
      (Filter.comap (fun x : ℝ => (x : EReal)) (𝓝[Set.Ioo r₀ r₁] e)) := by
  rw [tendsto_comap_iff]
  have h1 : Tendsto (fun z : EReal => -z) (𝓝[Set.Ioo (-r₁) (-r₀)] (-e)) (𝓝[Set.Ioo r₀ r₁] e) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have := (continuous_neg (G := EReal)).tendsto (-e)
      rw [neg_neg] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      refine ⟨?_, ?_⟩
      · have := EReal.neg_lt_neg_iff.2 hz.2; rwa [neg_neg] at this
      · have := EReal.neg_lt_neg_iff.2 hz.1; rwa [neg_neg] at this
  have h2 := h1.comp (tendsto_comap (f := fun x : ℝ => (x : EReal)))
  refine h2.congr (fun x => ?_)
  simp [EReal.coe_neg]

end EKLeft

open EthierKurtz EKLeft in
theorem solution
    (r₀ r₁ : EReal) (hends : r₀ < r₁)
    (a b : ℝ → ℝ) (r : ℝ)
    (hr : r₀ < (r : EReal) ∧ (r : EReal) < r₁)
    (ha : ContinuousOn a {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁})
    (hb : ContinuousOn b {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁})
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    (q₀ : ℝ)
    (hq₀ : (diffusionBoundaryTests a b r r₀).1 < ∞ → (diffusionBoundaryTests a b r r₀).2 < ∞ →
      q₀ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ψ : ℝ → ℝ,
      ContDiffOn ℝ 2 ψ {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁} ∧
      (∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ →
        ψ x = a x / 2 * deriv (deriv ψ) x + b x * deriv ψ x) ∧
      (∃ x : ℝ, r₀ < (x : EReal) ∧ (x : EReal) < r₁ ∧ ψ x ≠ 0) ∧
      ∃ ℓ : ℝ,
        Tendsto ψ (Filter.comap (fun x : ℝ => (x : EReal)) (𝓝[Set.Ioo r₀ r₁] r₀)) (𝓝 ℓ) ∧
        ((diffusionBoundaryTests a b r r₀).1 < ∞ → (diffusionBoundaryTests a b r r₀).2 = ∞ →
          ℓ = 0) ∧
        ((diffusionBoundaryTests a b r r₀).1 < ∞ → (diffusionBoundaryTests a b r r₀).2 < ∞ →
          ∃ L : ℝ, Tendsto (fun x => Real.exp (boundaryDriftPrimitive a b r x) * deriv ψ x)
            (Filter.comap (fun x : ℝ => (x : EReal)) (𝓝[Set.Ioo r₀ r₁] r₀)) (𝓝 L) ∧
            q₀ * ℓ = 1 * (1 - q₀) * L) := by
  obtain ⟨hB, htests, -⟩ := boundaryDiffusionGraph_reflect r₀ r₁ a b r (fun _ => 0)
  have hmaps : Set.MapsTo (fun y : ℝ => -y) {x : ℝ | -r₁ < (x : EReal) ∧ (x : EReal) < -r₀}
      {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁} := by
    intro y hy
    refine ⟨?_, ?_⟩
    · have := EReal.neg_lt_neg_iff.2 hy.2; rwa [neg_neg, ← EReal.coe_neg] at this
    · have := EReal.neg_lt_neg_iff.2 hy.1; rwa [neg_neg, ← EReal.coe_neg] at this
  have hmaps' : Set.MapsTo (fun y : ℝ => -y) {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁}
      {x : ℝ | -r₁ < (x : EReal) ∧ (x : EReal) < -r₀} := by
    intro y hy
    refine ⟨?_, ?_⟩
    · rw [EReal.coe_neg]; exact EReal.neg_lt_neg_iff.2 hy.2
    · rw [EReal.coe_neg]; exact EReal.neg_lt_neg_iff.2 hy.1
  have hends' : -r₁ < -r₀ := EReal.neg_lt_neg_iff.2 hends
  have hr' : -r₁ < ((-r : ℝ) : EReal) ∧ ((-r : ℝ) : EReal) < -r₀ := by
    rw [EReal.coe_neg]; exact ⟨EReal.neg_lt_neg_iff.2 hr.2, EReal.neg_lt_neg_iff.2 hr.1⟩
  have ha' : ContinuousOn (fun y => a (-y)) {x : ℝ | -r₁ < (x : EReal) ∧ (x : EReal) < -r₀} :=
    ha.comp continuous_neg.continuousOn hmaps
  have hb' : ContinuousOn (fun y => -b (-y)) {x : ℝ | -r₁ < (x : EReal) ∧ (x : EReal) < -r₀} :=
    (hb.comp continuous_neg.continuousOn hmaps).neg
  have hpos' : ∀ y : ℝ, -r₁ < (y : EReal) → (y : EReal) < -r₀ → 0 < a (-y) :=
    fun y h1 h2 => by
      have := hmaps ⟨h1, h2⟩
      exact hpos (-y) this.1 this.2
  have hq' : (diffusionBoundaryTests (fun y => a (-y)) (fun y => -b (-y)) (-r) (-r₀)).1 < ∞ →
      (diffusionBoundaryTests (fun y => a (-y)) (fun y => -b (-y)) (-r) (-r₀)).2 < ∞ →
      q₀ ∈ Set.Icc (0 : ℝ) 1 := by
    rw [htests r₀]; exact hq₀
  obtain ⟨ψ', hC, he, ⟨x', hx'0, hx'1, hx'ne⟩, ℓ, hlim, hexit, hreg⟩ :=
    boundaryDiffusion_right_solution (-r₁) (-r₀) hends' (fun y => a (-y)) (fun y => -b (-y)) (-r)
      hr' ha' hb' hpos' q₀ hq'
  rw [htests r₀] at hexit hreg
  have hT : Tendsto (fun x : ℝ => -x)
      (Filter.comap (fun x : ℝ => (x : EReal)) (𝓝[Set.Ioo r₀ r₁] r₀))
      (Filter.comap (fun x : ℝ => (x : EReal)) (𝓝[Set.Ioo (-r₁) (-r₀)] (-r₀))) := by
    have := tendsto_neg_FF (-r₁) (-r₀) (-r₀)
    simpa only [neg_neg] using this
  have hd1 : deriv (fun x => ψ' (-x)) = fun x => -deriv ψ' (-x) := by
    funext x; exact deriv_comp_neg _ x
  have hd2 : deriv (deriv (fun x => ψ' (-x))) = fun x => deriv (deriv ψ') (-x) := by
    rw [hd1]; funext x
    rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
  refine ⟨fun x => ψ' (-x), hC.comp (contDiff_neg.contDiffOn) hmaps', ?_, ?_, ℓ, ?_, hexit, ?_⟩
  · intro x h0 h1
    rw [hd2, hd1]
    have := hmaps' ⟨h0, h1⟩
    simp only
    rw [he (-x) this.1 this.2]
    ring
  · refine ⟨-x', ?_, ?_, by simpa using hx'ne⟩
    · have := hmaps ⟨hx'0, hx'1⟩; exact this.1
    · have := hmaps ⟨hx'0, hx'1⟩; exact this.2
  · exact hlim.comp hT
  · intro hu hv
    obtain ⟨L, hL, hrel⟩ := hreg hu hv
    refine ⟨-L, ?_, by rw [hrel]; ring⟩
    have := (hL.comp hT).neg
    refine this.congr (fun x => ?_)
    simp only [Function.comp, hd1, hB, neg_neg, mul_neg]
