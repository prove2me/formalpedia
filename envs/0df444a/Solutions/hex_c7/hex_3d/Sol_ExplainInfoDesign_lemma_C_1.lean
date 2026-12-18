-- Prove2me | solution 1 for ExplainInfoDesign.lemma_C_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:11:31.641885+00:00
-- url     : https://prove2.me/submissions/ff310f34-a255-4583-bd13-19ec9e5a29df

import Mathlib
import Definitions.hex_04.hex_22.Def_ExplainInfoDesign_Centroid
open MeasureTheory Set Filter Topology

namespace CBaux
open ExplainInfoDesign

lemma core (m : ℕ) (S : Set (Fin m → ℝ)) (hS : Convex ℝ S) (hSc : S ⊆ cube m)
    (φ : (Fin m → ℝ) → ℝ) (hφc : Continuous φ)
    (hφa : ∀ (l : ℝ) (x y : Fin m → ℝ), φ (l • x + (1 - l) • y) = l * φ x + (1 - l) * φ y)
    (hφ0 : ∀ x ∈ S, 0 ≤ φ x) (p : Fin m → ℝ) (hp : p ∈ S) :
    φ p * volume.real S ≤ ((m:ℝ) + 1) * ∫ x in S, φ x := by
  set V := volume.real S with hV
  set I := ∫ x in S, φ x with hI
  have hSn : NullMeasurableSet S volume := hS.nullMeasurableSet volume
  have hint : IntegrableOn φ S volume :=
    (hφc.continuousOn.integrableOn_compact isCompact_Icc).mono_set hSc
  have key : ∀ l : ℝ, 0 < l → l < 1 → l ^ m * (l * I + (1 - l) * (φ p * V)) ≤ I := by
    intro l hl0 hl1
    set T : (Fin m → ℝ) → (Fin m → ℝ) := fun x => l • x + (1 - l) • p with hT
    have hTinj : Function.Injective T := by
      intro x y hxy
      have : l • x = l • y := by simpa [T] using hxy
      exact smul_right_injective _ hl0.ne' this
    have hTS : T '' S ⊆ S := by
      rintro _ ⟨x, hx, rfl⟩
      exact hS hx hp hl0.le (by linarith) (by ring)
    set g := (T '' S).indicator φ with hg
    have h1 : ∫ y, g y ≤ I := by
      rw [hI, ← integral_indicator₀ hSn]
      apply integral_mono_of_nonneg
      · exact Eventually.of_forall fun y => by
          by_cases hy : y ∈ T '' S
          · simp only [g, indicator_of_mem hy, Pi.zero_apply]; exact hφ0 y (hTS hy)
          · simp [g, indicator_of_notMem hy]
      · exact hint.integrable_indicator₀ hSn
      · exact Eventually.of_forall fun y => by
          by_cases hy : y ∈ T '' S
          · simp only [g, indicator_of_mem hy, indicator_of_mem (hTS hy), le_refl]
          · simp only [g, indicator_of_notMem hy]
            exact indicator_nonneg (fun z hz => hφ0 z hz) y
    have hcomp : ∀ x, g (T x) = S.indicator (fun x => l * φ x + (1 - l) * φ p) x := by
      intro x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, hg, indicator_of_mem (mem_image_of_mem T hx), hT, hφa]
      · rw [indicator_of_notMem hx, hg, indicator_of_notMem]
        rwa [hTinj.mem_set_image]
    have e1 : ∫ x, g (T x) = |(l ^ m)⁻¹| * ∫ y, g y := by
      have := Measure.integral_comp_smul volume (fun y => g (y + (1 - l) • p)) l
      simp only [Module.finrank_fin_fun, smul_eq_mul] at this
      rw [integral_add_right_eq_self (fun y => g y)] at this
      exact this
    rw [funext hcomp, integral_indicator₀ hSn, integral_add (hint.const_mul l) (integrableOn_const ((measure_mono hSc).trans_lt isCompact_Icc.measure_lt_top |>.ne)),
      integral_const_mul, integral_const, measureReal_restrict_apply_univ, smul_eq_mul,
      abs_of_pos (by positivity)] at e1
    have hpos : 0 < l ^ m := by positivity
    have : ∫ y, g y = l ^ m * (l * I + V * ((1 - l) * φ p)) := by
      rw [e1]; field_simp
    rw [this] at h1
    calc _ = l ^ m * (l * I + V * ((1 - l) * φ p)) := by ring
      _ ≤ I := h1
  -- pass to the limit l → 1⁻
  have key2 : ∀ l : ℝ, 0 < l → l < 1 →
      0 ≤ I * (∑ j ∈ Finset.range (m + 1), l ^ j) - l ^ m * (φ p * V) := by
    intro l hl0 hl1
    have hg := geom_sum_mul l (m + 1)
    have hk := key l hl0 hl1
    have h1l : 0 < 1 - l := by linarith
    have : (1 - l) * (I * (∑ j ∈ Finset.range (m + 1), l ^ j) - l ^ m * (φ p * V)) ≥ 0 := by
      have e : (1 - l) * (I * (∑ j ∈ Finset.range (m + 1), l ^ j) - l ^ m * (φ p * V))
          = I - l ^ m * (l * I + (1 - l) * (φ p * V)) := by
        linear_combination (-I) * hg
      rw [e]; linarith
    exact nonneg_of_mul_nonneg_right (by linarith) h1l
  have hcont : Continuous fun l : ℝ =>
      I * (∑ j ∈ Finset.range (m + 1), l ^ j) - l ^ m * (φ p * V) := by fun_prop
  have hlim := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  have hev : ∀ᶠ l in 𝓝[<] (1:ℝ), 0 ≤ I * (∑ j ∈ Finset.range (m + 1), l ^ j) - l ^ m * (φ p * V) := by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with l hl
    exact key2 l hl.1 hl.2
  have h := ge_of_tendsto hlim hev
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul] at h
  push_cast at h
  linarith

end CBaux

open ExplainInfoDesign CBaux in
theorem cb_bounds (m : ℕ) (S : Set (Fin m → ℝ)) (hS : Convex ℝ S) (hSc : S ⊆ cube m)
    (hvol : 0 < volume S) : ∀ p ∈ S, ∀ k : Fin m,
      p k ≤ ((m : ℝ) + 1) * centroid S k ∧ 1 - p k ≤ ((m : ℝ) + 1) * (1 - centroid S k) := by
  intro p hp k
  have hfin : volume S < ⊤ := (measure_mono hSc).trans_lt isCompact_Icc.measure_lt_top
  have hV : 0 < volume.real S := ENNReal.toReal_pos hvol.ne' hfin.ne
  have hid : IntegrableOn (fun x : Fin m → ℝ => x) S volume :=
    (continuous_id.continuousOn.integrableOn_compact isCompact_Icc).mono_set hSc
  have hcen : centroid S k = (volume.real S)⁻¹ * ∫ x in S, x k := by
    unfold centroid
    rw [Pi.smul_apply, smul_eq_mul]
    congr 1
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).integral_comp_comm hid).symm
  have hk : IntegrableOn (fun x : Fin m → ℝ => x k) S volume :=
    ((continuous_apply k).continuousOn.integrableOn_compact isCompact_Icc).mono_set hSc
  have h01 : ∀ x ∈ S, 0 ≤ x k ∧ x k ≤ 1 := fun x hx => ⟨(hSc hx).1 k, (hSc hx).2 k⟩
  have A := core m S hS hSc (fun x => x k) (continuous_apply k)
    (fun l x y => by simp) (fun x hx => (h01 x hx).1) p hp
  have B := core m S hS hSc (fun x => 1 - x k) (by fun_prop)
    (fun l x y => by simp; ring) (fun x hx => by linarith [(h01 x hx).2]) p hp
  rw [integral_sub (integrableOn_const hfin.ne : IntegrableOn (fun _ => (1:ℝ)) S volume) hk, integral_const, measureReal_restrict_apply_univ,
    smul_eq_mul, mul_one] at B
  rw [hcen]
  constructor
  · calc p k = (p k * volume.real S) * (volume.real S)⁻¹ := by field_simp
      _ ≤ ((m:ℝ) + 1) * (∫ x in S, x k) * (volume.real S)⁻¹ := by gcongr
      _ = _ := by ring
  · calc 1 - p k = ((1 - p k) * volume.real S) * (volume.real S)⁻¹ := by field_simp
      _ ≤ ((m:ℝ) + 1) * (volume.real S - ∫ x in S, x k) * (volume.real S)⁻¹ := by gcongr
      _ = _ := by field_simp

open ExplainInfoDesign in
theorem solution (m : ℕ) (S : Set (Fin m → ℝ)) (hS : Convex ℝ S) (hSc : S ⊆ cube m)
    (hvol : 0 < volume S) : ∀ p ∈ S, ∀ k : Fin m, p k ≤ ((m : ℝ) + 1) * centroid S k :=
  fun p hp k => (cb_bounds m S hS hSc hvol p hp k).1
