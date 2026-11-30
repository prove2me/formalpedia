-- Prove2me | solution 1 for FoundationsML.ModelSelection.phi_minimizer_sign
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:36:02.758049+00:00
-- url     : https://prove2.me/submissions/ff31f069-7e9e-46d7-bfe0-004d5098b6e5

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise

open Filter Topology

namespace FoundationsML.ModelSelection.P46Aux

lemma key (Φ : ℝ → ℝ) (hconv : ConvexOn ℝ Set.univ Φ) (d : ℝ) (hdiff : HasDerivAt Φ d 0)
    (hd : 0 < d) (e : ℝ) (he : 1 / 2 < e) (he1 : e ≤ 1) (u : ℝ)
    (hmin : ∀ v, e * Φ (-u) + (1 - e) * Φ u ≤ e * Φ (-v) + (1 - e) * Φ v) : 0 < u := by
  set g : ℝ → ℝ := fun v => e * Φ (-v) + (1 - e) * Φ v with hg
  have hneg : HasDerivAt (fun v : ℝ => Φ (-v)) (d * -1) 0 := by
    have h1 : HasDerivAt Φ d (-0) := by simpa using hdiff
    exact h1.comp 0 (hasDerivAt_neg 0)
  have hgd : HasDerivAt g (e * (d * -1) + (1 - e) * d) 0 :=
    (hneg.const_mul e).add (hdiff.const_mul (1 - e))
  have hD : e * (d * -1) + (1 - e) * d < 0 := by nlinarith
  have hs := (hasDerivAt_iff_tendsto_slope.1 hgd).mono_left
    (nhdsWithin_mono _ (fun t (ht : (0:ℝ) < t) => ne_of_gt ht))
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), slope g 0 t < 0 := hs.eventually (Iio_mem_nhds hD)
  obtain ⟨ε, hε1, hε2⟩ := (hev.and self_mem_nhdsWithin).exists
  have hε2' : (0:ℝ) < ε := hε2
  have hlt : g ε < g 0 := by
    rw [slope_def_field] at hε1
    have := (div_neg_iff.1 hε1)
    rcases this with ⟨_, h⟩ | ⟨h, _⟩
    · linarith
    · linarith
  by_contra hu
  push_neg at hu
  have hgu : g u ≤ g ε := hmin ε
  rcases eq_or_lt_of_le hu with h0 | h0
  · rw [h0] at hgu; linarith
  · -- 0 = a * u + b * ε
    set a := ε / (ε - u)
    set b := -u / (ε - u)
    have hpos : 0 < ε - u := by linarith
    have ha : 0 ≤ a := div_nonneg hε2'.le hpos.le
    have hb : 0 ≤ b := div_nonneg (by linarith) hpos.le
    have hab : a + b = 1 := by simp only [a, b]; field_simp; ring
    have hc : a * u + b * ε = 0 := by simp only [a, b]; field_simp; ring
    have hc' : a * (-u) + b * (-ε) = 0 := by linarith
    have c1 := hconv.2 (Set.mem_univ u) (Set.mem_univ ε) ha hb hab
    have c2 := hconv.2 (Set.mem_univ (-u)) (Set.mem_univ (-ε)) ha hb hab
    simp only [smul_eq_mul] at c1 c2
    rw [hc] at c1; rw [hc'] at c2
    have he0 : 0 ≤ e := by linarith
    have he1' : 0 ≤ 1 - e := by linarith
    have d1 := mul_le_mul_of_nonneg_left c2 he0
    have d2 := mul_le_mul_of_nonneg_left c1 he1'
    have hg0 : g 0 ≤ a * g u + b * g ε := by
      simp only [hg, neg_zero]
      linarith
    have h3 := mul_le_mul_of_nonneg_left hgu ha
    have h4 : a * g ε + b * g ε = g ε := by rw [← add_mul, hab, one_mul]
    linarith

end FoundationsML.ModelSelection.P46Aux

open FoundationsML.ModelSelection in
theorem solution {X : Type*} (η : X → ℝ) (Φ : ℝ → ℝ) (hΦconv : ConvexOn ℝ Set.univ Φ)
    (d : ℝ) (hΦdiff : HasDerivAt Φ d 0) (hd : 0 < d) (x : X) (hη : η x ∈ Set.Icc (0 : ℝ) 1)
    (u : ℝ) (hmin : ∀ v, PhiLossPointwise η Φ x u ≤ PhiLossPointwise η Φ x v) :
    (0 < BayesScore η x → 0 < u) ∧ (BayesScore η x < 0 → u < 0) ∧
      (u = 0 → BayesScore η x = 0) := by
  obtain ⟨h0, h1⟩ := hη
  simp only [PhiLossPointwise] at hmin
  have pos : 0 < BayesScore η x → 0 < u := by
    intro hb
    simp only [BayesScore] at hb
    exact P46Aux.key Φ hΦconv d hΦdiff hd (η x) (by linarith) h1 u hmin
  have neg : BayesScore η x < 0 → u < 0 := by
    intro hb
    simp only [BayesScore] at hb
    have := P46Aux.key Φ hΦconv d hΦdiff hd (1 - η x) (by linarith) (by linarith) (-u)
      (fun v => by
        have := hmin (-v)
        simp only [neg_neg] at this ⊢
        linarith)
    linarith
  refine ⟨pos, neg, fun hu => ?_⟩
  rcases lt_trichotomy (BayesScore η x) 0 with h | h | h
  · exact absurd (neg h) (by rw [hu]; exact lt_irrefl 0)
  · exact h
  · exact absurd (pos h) (by rw [hu]; exact lt_irrefl 0)
