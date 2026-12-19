-- Prove2me | solution 1 for RobustTrust.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:42:54.952725+00:00
-- url     : https://prove2.me/submissions/b84be5da-6a47-491b-b818-f5b06a59f6bd

import Mathlib
import Definitions.hex_17.hex_45.Def_RobustTrust_Binary
open MeasureTheory ProbabilityTheory Set

open RobustTrust

private theorem masses {U : ℝ → ℝ} (hd : DifferentiableOn ℝ U (Icc 0 1))
    (hdd : DifferentiableOn ℝ (derivWithin U (Icc 0 1)) (Icc 0 1))
    (hc : StrictConvexOn ℝ (Icc 0 1) U) {l h : ℝ} (hl : 0 ≤ l) (hlt : l < h) (hh : h ≤ 1) :
    IntervalIntegrable (secondDeriv U) volume l h ∧ 0 < ∫ x in l..h, secondDeriv U x := by
  have hm := hc.strictMonoOn_derivWithin hd
  have hct := hdd.continuousOn.mono (Icc_subset_Icc hl hh)
  have der (x) (hx : x ∈ Ioo l h) :
      HasDerivAt (derivWithin U (Icc 0 1)) (secondDeriv U x) x := by
    have h0 := hl.trans_lt hx.1
    have h1 := hx.2.trans_le hh
    exact (hdd x ⟨h0.le, h1.le⟩).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds h0 h1)
  have hin : IntervalIntegrable (secondDeriv U) volume l h := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).mpr
    exact intervalIntegral.integrableOn_deriv_of_nonneg hct der
      (fun _ _ => hm.monotoneOn.derivWithin_nonneg)
  refine ⟨hin, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hct der hin]
  exact sub_pos.mpr (hm ⟨hl, hlt.le.trans hh⟩ ⟨hl.trans hlt.le, hh⟩ hlt)

private theorem integratePair {l h : ℝ} (hl : l ≤ h) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume l h) (hg : IntervalIntegrable g volume l h)
    (a b c d : ℝ) (hp : ∀ x ∈ Icc l h, a * (x * f x) + b * g x ≤ c * f x + d * (x * g x)) :
    a * (∫ x in l..h, x * f x) + b * (∫ x in l..h, g x) ≤
    c * (∫ x in l..h, f x) + d * (∫ x in l..h, x * g x) := by
  have hf' : IntervalIntegrable (fun x => x * f x) volume l h := hf.continuousOn_mul continuousOn_id
  have hg' : IntervalIntegrable (fun x => x * g x) volume l h := hg.continuousOn_mul continuousOn_id
  have hi := intervalIntegral.integral_mono_on hl ((hf'.const_mul a).add (hg.const_mul b))
    ((hf.const_mul c).add (hg'.const_mul d)) hp
  rw [intervalIntegral.integral_add (hf'.const_mul a) (hg.const_mul b),
    intervalIntegral.integral_add (hf.const_mul c) (hg'.const_mul d)] at hi
  simpa only [intervalIntegral.integral_const_mul] using hi

theorem solution (U₁ U₂ : ℝ → ℝ)
    (hd₁ : DifferentiableOn ℝ U₁ (Icc 0 1)) (hdd₁ : DifferentiableOn ℝ (derivWithin U₁ (Icc 0 1)) (Icc 0 1))
    (hd₂ : DifferentiableOn ℝ U₂ (Icc 0 1)) (hdd₂ : DifferentiableOn ℝ (derivWithin U₂ (Icc 0 1)) (Icc 0 1))
    (hc₁ : StrictConvexOn ℝ (Icc 0 1) U₁) (hc₂ : StrictConvexOn ℝ (Icc 0 1) U₂)
    (hdec : IsLessInfoSensitive (secondDeriv U₁) (secondDeriv U₂))
    (lo hi : ℝ) (hlo : 0 ≤ lo) (hle : lo ≤ hi) (hhi : hi ≤ 1) :
    cutoffB (secondDeriv U₁) lo hi ≤ cutoffB (secondDeriv U₂) lo hi := by
  unfold cutoffB
  split <;> rename_i hl
  · let f := secondDeriv U₁
    let g := secondDeriv U₂
    obtain ⟨hf, pf⟩ := masses hd₁ hdd₁ hc₁ hlo hl hhi
    obtain ⟨hg, pg⟩ := masses hd₂ hdd₂ hc₂ hlo hl hhi
    rw [div_le_div_iff₀ pf pg]
    have he := integratePair hle hf hg (∫ y in lo..hi, g y) (∫ y in lo..hi, y * f y)
        (∫ y in lo..hi, y * g y) (∫ y in lo..hi, f y) (by
      intro x hx
      have he' := integratePair hle hf hg (g x) (x * f x) (x * g x) (f x) (by
        intro y hy
        change g x * (y * f y) + x * f x * g y ≤ x * g x * f y + f x * (y * g y)
        rcases le_total x y with h|h
        · have hh : f y * g x ≤ f x * g y := hdec x y (hlo.trans hx.1) h (hy.2.trans hhi)
          linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hh)]
        · have hh : f x * g y ≤ f y * g x := hdec y x (hlo.trans hy.1) h (hx.2.trans hhi)
          linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hh)])
      dsimp [f, g] at he'
      linarith only [he'])
    linarith only [he]
  · exact le_rfl
