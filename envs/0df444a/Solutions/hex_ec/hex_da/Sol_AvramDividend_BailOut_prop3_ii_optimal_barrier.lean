-- Prove2me | solution 1 for AvramDividend.BailOut.prop3_ii_optimal_barrier
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:12:44.514952+00:00
-- url     : https://prove2.me/submissions/792b3405-f25b-463e-9eec-9a8438e96e32

import Mathlib
import Definitions.hex_5b.hex_2b.Def_AvramDividend_BailOut_ScaleFunction
import Definitions.hex_d5.hex_85.Def_AvramDividend_BailOut_BarrierCandidates
import Definitions.hex_a2.hex_13.Def_AvramDividend_BailOut_BailOutProblem
import Theorems.hex_6f.hex_43.Thm_AvramDividend_BailOut_dStar_finite
import Theorems.hex_00.hex_c1.Thm_AvramDividend_BailOut_bailout_verification
import Theorems.hex_8d.hex_85.Thm_AvramDividend_BailOut_vbar_dstar_props
import Theorems.hex_e5.hex_a0.Thm_AvramDividend_BailOut_double_barrier_exists_pos
import Theorems.hex_5f.hex_39.Thm_AvramDividend_BailOut_double_barrier_value_pos
import Theorems.hex_ed.hex_b2.Thm_AvramDividend_BailOut_scale_zero_of_bv


open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.L1Aux

lemma W_intervalIntegrable (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (t : ℝ) (ht : 0 ≤ t) :
    IntervalIntegrable W volume 0 t := by
  apply ContinuousOn.intervalIntegrable
  apply hcont.mono
  intro x hx
  rw [uIcc_of_le ht] at hx
  exact hx.1

lemma Wbar_continuousOn (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (t : ℝ) (ht : 0 ≤ t) :
    ContinuousOn (Wbar W) (Icc 0 t) := by
  have := intervalIntegral.continuousOn_primitive_interval' (W_intervalIntegrable W hcont t ht)
    (left_mem_uIcc (a := (0:ℝ)) (b := t))
  rw [uIcc_of_le ht] at this
  exact this

lemma Wbar_hasDerivAt (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (Wbar W) (W x) x := by
  have hca : ContinuousAt W x := hcont.continuousAt (Ici_mem_nhds hx)
  apply intervalIntegral.integral_hasDerivAt_right (W_intervalIntegrable W hcont x hx.le)
  · exact (hcont.mono (fun z hz => le_of_lt hz)).stronglyMeasurableAtFilter isOpen_Ioi x hx
  · exact hca

lemma lemma1_core (W : ℝ → ℝ) (hnn : ∀ y, 0 ≤ W y)
    (hcont : ContinuousOn W (Ici 0)) (hpos : ∀ x, 0 < x → 0 < W x)
    (hd : ∀ x, 0 < x → 0 < deriv W x)
    (hratio : ∀ a b, 0 < a → a ≤ b → W a / deriv W a ≤ W b / deriv W b) :
    ∀ a y, 0 < a → y ∈ Icc 0 a → Wbar W y / Wbar W a ≤ W y / W a := by
  have hWd : ∀ x, 0 < x → HasDerivAt W (deriv W x) x := fun x hx =>
    (differentiableAt_of_deriv_ne_zero (hd x hx).ne').hasDerivAt
  -- Step 1: Wbar t * W' t ≤ W t ^ 2
  have key : ∀ t, 0 < t → Wbar W t * deriv W t ≤ W t ^ 2 := by
    intro t ht
    set r := W t / deriv W t with hr
    have hφmono : MonotoneOn (fun x => W x * r - Wbar W x) (Icc 0 t) := by
      have hderφ : ∀ x ∈ Ioo 0 t,
          HasDerivAt (fun x => W x * r - Wbar W x) (deriv W x * r - W x) x := by
        intro x hx
        exact ((hWd x hx.1).mul_const r).sub (Wbar_hasDerivAt W hcont x hx.1)
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · apply ContinuousOn.sub
        · exact (hcont.mono Icc_subset_Ici_self).mul continuousOn_const
        · exact Wbar_continuousOn W hcont t ht.le
      · rw [interior_Icc]
        intro x hx; exact (hderφ x hx).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro x hx
        rw [(hderφ x hx).deriv]
        have h1 := hratio x t hx.1 hx.2.le
        have h2 := hd x hx.1
        have : W x = deriv W x * (W x / deriv W x) := by field_simp
        rw [this]
        have : deriv W x * (W x / deriv W x) ≤ deriv W x * r :=
          mul_le_mul_of_nonneg_left h1 h2.le
        linarith
    have := hφmono (left_mem_Icc.2 ht.le) (right_mem_Icc.2 ht.le) ht.le
    simp only at this
    have hW0 : Wbar W 0 = 0 := by simp [Wbar]
    rw [hW0] at this
    have h0 : 0 ≤ W 0 * r := mul_nonneg (hnn 0) (div_pos (hpos t ht) (hd t ht)).le
    have hle : Wbar W t ≤ W t * r := by linarith
    have hdt := hd t ht
    calc Wbar W t * deriv W t ≤ W t * r * deriv W t := mul_le_mul_of_nonneg_right hle hdt.le
      _ = W t ^ 2 := by rw [hr]; field_simp
  -- Step 2: Wbar / W is monotone on (0, ∞)
  have hgmono : MonotoneOn (fun x => Wbar W x / W x) (Ioi 0) := by
    have hderg : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (fun x => Wbar W x / W x)
        ((W x * W x - Wbar W x * deriv W x) / W x ^ 2) x := by
      intro x hx
      exact (Wbar_hasDerivAt W hcont x hx).div (hWd x hx) (hpos x hx).ne'
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · intro x hx; exact (hderg x hx).continuousAt.continuousWithinAt
    · rw [interior_Ioi]; intro x hx; exact (hderg x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro x hx
      rw [(hderg x hx).deriv]
      apply div_nonneg _ (sq_nonneg _)
      have := key x hx
      nlinarith
  intro a y ha hy
  have hWa := hpos a ha
  have hWbara : 0 < Wbar W a := by
    have := key a ha
    -- Wbar W a > 0 since W > 0 on (0, a]
    unfold Wbar
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (W_intervalIntegrable W hcont a ha.le)
      (fun z hz => hpos z hz.1) ha
  rcases hy.1.lt_or_eq with hy0 | hy0
  · have := hgmono hy0 ha hy.2
    simp only at this
    rw [div_le_div_iff₀ hWbara hWa]
    rw [div_le_div_iff₀ (hpos y hy0) hWa] at this
    linarith
  · rw [← hy0]
    have : Wbar W 0 = 0 := by simp [Wbar]
    rw [this, zero_div]
    exact div_nonneg (hnn 0) hWa.le

end AvramDividend.BailOut.L1Aux



open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.SCalc

open AvramDividend.BailOut AvramDividend.BailOut.L1Aux

lemma Zq_hasDerivAt (q : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (Zq q W) (q * W x) x := by
  unfold Zq
  exact ((Wbar_hasDerivAt W hcont x hx).const_mul q).const_add 1

lemma Zq_continuousOn (q : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (t : ℝ) (ht : 0 ≤ t) :
    ContinuousOn (Zq q W) (Icc 0 t) := by
  unfold Zq
  exact continuousOn_const.add (continuousOn_const.mul (Wbar_continuousOn W hcont t ht))

lemma Zbar_hasDerivAt (q : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (Zbar q W) (Zq q W x) x := by
  unfold Zbar
  have hii : IntervalIntegrable (Zq q W) volume 0 x := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx.le]; exact Zq_continuousOn q W hcont x hx.le
  have hcOn : ContinuousOn (Zq q W) (Ioi 0) := fun z hz =>
    (Zq_hasDerivAt q W hcont z hz).continuousAt.continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right hii
    (hcOn.stronglyMeasurableAtFilter isOpen_Ioi x hx) (Zq_hasDerivAt q W hcont x hx).continuousAt

/-- For `0 < y < d*`, `G(y) > 0`. -/
lemma Gfun_pos_below (q φ : ℝ) (W : ℝ → ℝ) (y : ℝ) (hy : 0 < y)
    (hlt : ENNReal.ofReal y < dStar q φ W) : 0 < Gfun q φ W y := by
  by_contra h
  push Not at h
  have : dStar q φ W ≤ ENNReal.ofReal y := by
    unfold dStar
    exact iInf₂_le_of_le y hy (iInf_le_of_le h le_rfl)
  exact absurd hlt (not_lt.2 this)

/-- `G` is continuous at every `a > 0` given continuity of `W'` on `(0,∞)`. -/
lemma Gfun_continuousAt (q φ : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0))
    (hdc : ContinuousOn (deriv W) (Ioi 0)) (a : ℝ) (ha : 0 < a) :
    ContinuousAt (Gfun q φ W) a := by
  unfold Gfun
  have h1 : ContinuousAt (Zq q W) a := (Zq_hasDerivAt q W hcont a ha).continuousAt
  have h2 : ContinuousAt (deriv W) a := hdc.continuousAt (Ioi_mem_nhds ha)
  have h3 : ContinuousAt W a := hcont.continuousAt (Ici_mem_nhds ha)
  exact ((continuousAt_const.mul h1).sub continuousAt_const).mul h2 |>.sub
    (continuousAt_const.mul (h3.pow 2))

/-- If `0 < d* < ∞` then `G(d*) ≥ 0`. -/
lemma Gfun_dStar_nonneg (q φ : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0))
    (hdc : ContinuousOn (deriv W) (Ioi 0)) (hfin : dStar q φ W ≠ ⊤)
    (hpos : 0 < (dStar q φ W).toReal) : 0 ≤ Gfun q φ W (dStar q φ W).toReal := by
  set a := (dStar q φ W).toReal with ha
  have hc := (Gfun_continuousAt q φ W hcont hdc a hpos).continuousWithinAt (s := Iio a)
  have hev : ∀ᶠ y in 𝓝[<] a, 0 < Gfun q φ W y := by
    filter_upwards [Ioo_mem_nhdsLT hpos] with y hy
    apply Gfun_pos_below q φ W y hy.1
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 hy.2
  exact ge_of_tendsto hc (hev.mono fun y hy => hy.le)

end AvramDividend.BailOut.SCalc



open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.P3Aux

open AvramDividend.BailOut AvramDividend.BailOut.L1Aux AvramDividend.BailOut.SCalc

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

lemma Zq_cwa (q : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) :
    ContinuousWithinAt (Zq q W) (Ici 0) 0 := by
  have h := Zq_continuousOn q W hcont 1 zero_le_one 0 ⟨le_rfl, zero_le_one⟩
  refine h.mono_of_mem_nhdsWithin ?_
  exact Icc_mem_nhdsGE one_pos

lemma Zbar_cwa (q : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) :
    ContinuousWithinAt (Zbar q W) (Ici 0) 0 := by
  have hint : IntervalIntegrable (Zq q W) volume 0 1 := by
    exact (Zq_continuousOn q W hcont 1 zero_le_one).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have h := intervalIntegral.continuousOn_primitive_interval' hint
    (left_mem_uIcc (a := (0:ℝ)) (b := 1))
  rw [uIcc_of_le zero_le_one] at h
  have h0 := h 0 ⟨le_rfl, zero_le_one⟩
  exact h0.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE one_pos)

/-- `a ↦ vbar a x` is right-continuous at `0` when `W 0 ≠ 0`. -/
lemma vbar_tendsto_zero (Lv : SpectrallyNegativeLevy P 𝓕) (q φ : ℝ) (hq : q ≠ 0) (W : ℝ → ℝ)
    (hcont : ContinuousOn W (Ici 0)) (hW0 : W 0 ≠ 0) (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun a => vbar Lv q φ W a x) (𝓝[>] 0) (𝓝 (vbar Lv q φ W 0 x)) := by
  have hZ := Zq_cwa q W hcont
  have hZb := Zbar_cwa q W hcont
  have hWc : ContinuousWithinAt W (Ici 0) 0 := hcont 0 self_mem_Ici
  have hden : q * W 0 ≠ 0 := mul_ne_zero hq hW0
  have hfrac : ContinuousWithinAt (fun a => (1 - φ * Zq q W a) / (q * W a)) (Ici 0) 0 :=
    (continuousWithinAt_const.sub (continuousWithinAt_const.mul hZ)).div
      (continuousWithinAt_const.mul hWc) hden
  have hmono : 𝓝[>] (0:ℝ) ≤ 𝓝[Ici 0] 0 := nhdsWithin_mono _ Ioi_subset_Ici_self
  rcases eq_or_lt_of_le hx with h0 | hpos
  · subst h0
    have hE : ContinuousWithinAt (fun a => φ * (Zbar q W 0 + Lv.psiDerivZero / q) +
        Zq q W 0 * ((1 - φ * Zq q W a) / (q * W a))) (Ici 0) 0 :=
      continuousWithinAt_const.add (continuousWithinAt_const.mul hfrac)
    have ht := hE.tendsto.mono_left hmono
    have hv0 : vbar Lv q φ W 0 0 = φ * (Zbar q W 0 + Lv.psiDerivZero / q) +
        Zq q W 0 * ((1 - φ * Zq q W 0) / (q * W 0)) := by
      simp [vbar]
    rw [hv0]
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha' : (0:ℝ) ≤ a := le_of_lt ha
    simp [vbar, ha']
  · have hE : ContinuousWithinAt (fun a => x - a + (φ * (Zbar q W a + Lv.psiDerivZero / q) +
        Zq q W a * ((1 - φ * Zq q W a) / (q * W a)))) (Ici 0) 0 :=
      (continuousWithinAt_const.sub continuousWithinAt_id).add
        ((continuousWithinAt_const.mul (hZb.add continuousWithinAt_const)).add (hZ.mul hfrac))
    have ht := hE.tendsto.mono_left hmono
    have hv0 : vbar Lv q φ W 0 x = x - 0 + (φ * (Zbar q W 0 + Lv.psiDerivZero / q) +
        Zq q W 0 * ((1 - φ * Zq q W 0) / (q * W 0))) := by
      simp [vbar, not_le.mpr hpos]
    rw [hv0]
    refine ht.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hpos] with a ha
    have : ¬ x ≤ a := not_le.mpr ha.2
    simp [vbar, this]

end AvramDividend.BailOut.P3Aux



open MeasureTheory Filter Topology
open scoped NNReal ENNReal

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} (Lv : AvramDividend.BailOut.SpectrallyNegativeLevy P 𝓕)
    (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {φ : ℝ} (hφ : 1 < φ)
    {W : ℝ → ℝ} (hW : Lv.triplet.IsScaleFunction q W) :
    AvramDividend.BailOut.dStar q φ W < ⊤ ∧
      ∀ x a : ℝ, 0 ≤ x → (0 < a ∨ (a = 0 ∧ Lv.triplet.BoundedVariation)) →
        AvramDividend.BailOut.vbar Lv q φ W a x ≤
          AvramDividend.BailOut.vbar Lv q φ W (AvramDividend.BailOut.dStar q φ W).toReal x := by
  open AvramDividend.BailOut in
  refine ⟨dStar_finite Lv hL hq hφ hW, fun x a hx ha => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := vbar_dstar_props Lv hL hq hφ hW
  have hpos : ∀ b : ℝ, 0 < b → vbar Lv q φ W b x ≤ vbar Lv q φ W (dStar q φ W).toReal x := by
    intro b hb
    obtain ⟨π, hπ⟩ := double_barrier_exists_pos Lv b hb x hx
    obtain ⟨hadm, hv⟩ := double_barrier_value_pos Lv hL hq hφ hW b hb x hx π hπ
    have := bailout_verification Lv hL hq hφ _ h1 h2 h3 h4 h5 h6 x hx π hadm
    rw [hv] at this
    exact_mod_cast this
  rcases ha with ha | ⟨rfl, hBV⟩
  · exact hpos a ha
  · obtain ⟨hd, hW0⟩ := scale_zero_of_bv Lv hL hq hW hBV
    have hW0' : W 0 ≠ 0 := by rw [hW0]; exact (one_div_pos.mpr hd).ne'
    have ht := AvramDividend.BailOut.P3Aux.vbar_tendsto_zero Lv q φ hq.ne' W hW.2.2.1 hW0' x hx
    refine le_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact hpos b hb

