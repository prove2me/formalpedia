-- Prove2me | solution 1 for SelectionBiasReg.lemma_5_12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:49:11.372846+00:00
-- url     : https://prove2.me/submissions/54250176-84b7-4003-a101-dfb5182f0fbf

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_a5.hex_49.Def_SelectionBiasReg_Identification
import Definitions.hex_ff.hex_e8.Def_SelectionBiasReg_Classical

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

namespace S5BF

lemma exists_good_large {P : ℝ → Prop} (hP : ∀ᵐ y ∂volume, P y) (M : ℝ) : ∃ y, M < y ∧ P y := by
  by_contra hc
  push Not at hc
  have : volume (Set.Ioi M) = 0 := by
    rw [Filter.Eventually, mem_ae_iff] at hP
    apply measure_mono_null _ hP
    intro y hy hPy
    exact hc y hy hPy
  rw [Real.volume_Ioi] at this
  exact ENNReal.top_ne_zero this

lemma gd1 (t : ℝ) : gaussDensity 1 t = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by
  simp [gaussDensity, gaussianPDFReal_def]

lemma bf_onesided (G : ℝ → ℝ) (hGlim : Filter.Tendsto G Filter.atTop (nhds 1))
    (ρL C : ℝ) (hρL : 0 < ρL) (r : ℝ) (hr : ρL ≤ r) (h : ℝ → ℝ) (hh : ∀ y, h y ≤ C)
    (g' : ℝ → ℝ) (hg' : ∀ y, g' y ≤ 1) (a a' : ℝ) (haa : a' < a)
    (heq : ∀ᵐ y ∂volume, G (r * y - h y) * gaussDensity 1 (y - a) =
      g' y * gaussDensity 1 (y - a')) : False := by
  obtain ⟨M0, hM0⟩ := Filter.eventually_atTop.1
    (hGlim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  set M := max (max 0 ((M0 + C) / ρL)) ((a + a') / 2 + 1 / (a - a'))
  obtain ⟨y, hyM, hy⟩ := exists_good_large heq M
  have hy0 : 0 < y := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hyM
  have hy1 : (M0 + C) / ρL < y := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hyM
  have hy2 : (a + a') / 2 + 1 / (a - a') < y := lt_of_le_of_lt (le_max_right _ _) hyM
  have ht : M0 ≤ r * y - h y := by
    have h1 : M0 + C < ρL * y := by rwa [div_lt_iff₀' hρL] at hy1
    have h2 : ρL * y ≤ r * y := mul_le_mul_of_nonneg_right hr hy0.le
    linarith [hh y]
  have hG := hM0 _ ht
  have hpos1 : 0 < gaussDensity 1 (y - a) := by rw [gd1]; positivity
  have hpos2 : 0 < gaussDensity 1 (y - a') := by rw [gd1]; positivity
  have hle : gaussDensity 1 (y - a) ≤ 2 * gaussDensity 1 (y - a') := by
    have e1 : 1 / 2 * gaussDensity 1 (y - a) ≤ G (r * y - h y) * gaussDensity 1 (y - a) :=
      mul_le_mul_of_nonneg_right hG.le hpos1.le
    have e2 : g' y * gaussDensity 1 (y - a') ≤ 1 * gaussDensity 1 (y - a') :=
      mul_le_mul_of_nonneg_right (hg' y) hpos2.le
    linarith
  rw [gd1, gd1] at hle
  have hc : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  have hle2 : Real.exp (-(y - a) ^ 2 / 2) ≤ 2 * Real.exp (-(y - a') ^ 2 / 2) := by
    have := hle
    rw [mul_left_comm] at this
    exact le_of_mul_le_mul_left this hc
  have hlog := Real.log_le_log (Real.exp_pos _) hle2
  rw [Real.log_exp, Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at hlog
  have hl2 := Real.log_two_lt_d9
  have hδ : 0 < a - a' := sub_pos.2 haa
  have h3 : 1 ≤ (y - (a + a') / 2) * (a - a') := by
    have : 1 / (a - a') < y - (a + a') / 2 := by linarith
    rw [div_lt_iff₀ hδ] at this; linarith
  nlinarith

end S5BF

end SelectionBiasReg

open SelectionBiasReg SelectionBiasReg.S5BF in
theorem solution {d : ℕ} (ρL ρU C : ℝ) (G : ℝ → ℝ) (hρL : 0 < ρL) (hρ : ρL ≤ ρU)
    (hG01 : ∀ t, G t ∈ Set.Icc (0 : ℝ) 1) (hGmono : Monotone G)
    (hGlim : Filter.Tendsto G Filter.atTop (nhds 1)) (DBF : Set (Measure (Rd d)))
    (hDprob : ∀ μ ∈ DBF, IsProbabilityMeasure μ) (hsep : SeparatesLinear DBF) :
    Condition1 (cartesian (linF d) (boundedFrictionS d ρL ρU C G) DBF {gaussDensity 1}) := by
  intro θ hθ θ' hθ' hD hpos hk
  obtain ⟨-, ⟨ρ, h, -, -, hρr, hhr, hs⟩, -, hq⟩ := hθ
  obtain ⟨-, ⟨ρ', h', -, -, hρr', hhr', hs'⟩, -, hq'⟩ := hθ'
  rw [Set.mem_singleton_iff] at hq hq'
  have hae := Measure.ae_ae_of_ae_prod hk
  have key : ∀ x, (∀ᵐ y ∂volume, θ.kernel (x, y) = θ'.kernel (x, y)) → θ.f x = θ'.f x := by
    intro x hx
    simp only [Tuple.kernel, obsKernel, hs, hs', hq, hq'] at hx
    rcases lt_trichotomy (θ.f x) (θ'.f x) with hlt | heq | hgt
    · exfalso
      exact bf_onesided G hGlim ρL C hρL (ρ' x) (hρr' x).1 (h' x) (fun y => (hhr' x y).2)
        (fun y => G (ρ x * y - h x y)) (fun y => (hG01 _).2) _ _ hlt
        (hx.mono fun y hy => hy.symm)
    · exact heq
    · exfalso
      exact bf_onesided G hGlim ρL C hρL (ρ x) (hρr x).1 (h x) (fun y => (hhr x y).2)
        (fun y => G (ρ' x * y - h' x y)) (fun y => (hG01 _).2) _ _ hgt hx
  have hnull : θ.D {x | θ.f x ≠ θ'.f x} = 0 := by
    rw [Filter.Eventually, mem_ae_iff] at hae
    apply measure_mono_null _ hae
    intro x hx hx'
    exact hx (key x hx')
  exact hpos.ne' hnull
