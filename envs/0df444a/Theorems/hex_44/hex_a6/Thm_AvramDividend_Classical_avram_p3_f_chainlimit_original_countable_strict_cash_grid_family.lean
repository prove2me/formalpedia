-- Prove2me | Theorems.hex_44.hex_a6.Thm_AvramDividend_Classical_avram_p3_f_chainlimit_original_countable_strict_cash_grid_family
-- name    : AvramDividend.Classical.avram_p3_f_chainlimit_original_countable_strict_cash_grid_family
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-04T16:23:18.549975+00:00
-- url     : https://prove2.me/theorems/44a6efc7-9807-44ae-8a4f-f736629bbd65
-- title:
--   Uniform original BV strict-cash C1 inequality along a countable physical mesh family
-- statement:
--   For the actual original bounded-variation Levy process and admissible right-payment dividend control, put all deterministic countably indexed strict-open physical grid/cash/terminal inequalities on one common full-measure event. Every grid member retains the exact time-zero dividend atom, source-before-payment chronology, actual negative jump correction, discount clock and cap crossing term. This source-exact countable event permits pathwise selection of a grid index after fixing omega; it does not assume stopped residual or generator compensation.
-- source:
--   Exact accepted original F13 strict-cash grid theorem 5f66fa7e; Mathlib pinned eventually_countable_forall intersection for the natural number grid family.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_5f.hex_66.Thm_AvramDividend_Classical_avram_p3_f_chainlimit_original_strict_cash_C1_grid_with_cap_correction
open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal BigOperators

theorem AvramDividend.Classical.avram_p3_f_chainlimit_original_countable_strict_cash_grid_family
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hBV : X.BoundedVariation)
    (x : ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hxc : ENNReal.ofReal x ≤ C)
    (w V : ℝ → ℝ)
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_smooth : ContDiffOn ℝ 1 w
      {z : ℝ | 0 < z ∧ ENNReal.ofReal z < C})
    (hw_grad : ∀ z : ℝ, 0 < z → ENNReal.ofReal z < C → 1 ≤ deriv w z)
    (hVtop : C = ⊤ → ∀ z : ℝ, V z = w z)
    (hVfinite : C ≠ ⊤ → ∀ z : ℝ,
      V z = if z ≤ C.toReal then w z
        else w C.toReal + (z - C.toReal))
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω -
            (rightLimit D t ω - D t ω)))
    (q : ℝ) (hq : 0 ≤ q)
    (u : ℕ → ℕ → ℝ≥0) (n : ℕ → ℕ)
    (b : ℕ → ℝ≥0) (S : ℕ → Finset ℕ)
    (hzero : ∀ k, (u k) 0 = 0)
    (hGrid : ∀ k i, i < n k → (u k) i ≤ (u k) (i + 1))
    (hFinal : ∀ k, (u k) (n k) < b k) :
    ∀ᵐ ω ∂P,
      ∀ k : ℕ,
      let u : ℕ → ℝ≥0 := u k
      let n : ℕ := n k
      let b : ℝ≥0 := b k
      let S : Finset ℕ := S k
      let J : ℝ≥0 → ℝ := fun t =>
        (∑' v : ℝ≥0, if 0 < v ∧ v ≤ t then
          Function.leftLim (fun z : ℝ≥0 => X.X z ω) v - X.X v ω
        else 0)
      let R : ℝ≥0 → ℝ := fun t =>
        ((t : ℝ) * X.drift - X.X t ω) - J t
      let Y : ℝ≥0 → ℝ := fun t => X.X t ω + J t
      let c : ℕ → ℝ := fun i => Y (u (i + 1)) - Y (u i)
      let j : ℕ → ℝ := fun i => J (u (i + 1)) - J (u i)
      let d : ℕ → ℝ := fun i => X.X (u (i + 1)) ω - X.X (u i) ω
      let z : ℕ → ℝ := fun i =>
        x + X.X (u i) ω - rightLimit D (u i) ω
      let e : ℕ → ℝ := fun i => Real.exp (-(q * (u i : ℝ)))
      let B : ℝ := |X.drift| * ((u n : ℝ) - (u 0 : ℝ)) +
        (R (u n) - R (u 0))
      let tail : ℝ := ∑ i ∈ Finset.range n,
        if i ∈ S then |c i| else |j i|
      let κ : ℕ → ℝ := fun i =>
        let p := x + X.X (u (i + 1)) ω - rightLimit D (u i) ω
        if C = ⊤ then 0
        else if p ≤ C.toReal then 0
        else w C.toReal + (p - C.toReal) - w p
      let cash : ℕ → ℝ := fun i =>
        (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩
            Ioc (u i : ℝ) (u (i + 1) : ℝ),
          ENNReal.ofReal (Real.exp (-(q * t)))
            ∂(dividendMeasure D ω)).toReal
      let post : ℕ → ℝ := fun i =>
        V (x + X.X (u i) ω - rightLimit D (u i) ω)
      let finalCash : ℝ :=
        (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩
            Ioo (u n : ℝ) (b : ℝ),
          ENNReal.ofReal (Real.exp (-(q * t)))
            ∂(dividendMeasure D ω)).toReal
      ∀ (hPre : ∀ i, i < n →
        (u (i + 1) : ℝ≥0∞) < ruinTime X x D ω)
        (hBPre : (b : ℝ≥0∞) < ruinTime X x D ω)
        (ε K : ℝ) (hε : 0 ≤ ε) (hK : 0 ≤ K)
        (htaylor : ∀ i, i < n →
          |w (z i + c i) - w (z i) - deriv w (z i) * c i| ≤
            ε * |c i|)
        (hlarge : ∀ i, i < n → i ∈ S →
          |w (z i + c i - j i) - w (z i - j i)| ≤ K * |c i| ∧
          |w (z i + c i) - w (z i)| ≤ K * |c i|)
        (hsmall : ∀ i, i < n → i ∉ S →
          |w (z i + c i - j i) - w (z i + c i)| ≤ K * |j i| ∧
          |w (z i - j i) - w (z i)| ≤ K * |j i|),
      rightLimit D 0 ω + (∑ i ∈ Finset.range n, cash i) + finalCash +
        Real.exp (-(q * (b : ℝ))) * w (riskProcess X x D b ω) ≤
        w x + (∑ i ∈ Finset.range n,
          e i * ((w (z i - j i) - w (z i)) +
            deriv w (z i) * c i)) +
        e n * (V (x + X.X b ω - rightLimit D (u n) ω) -
          V (x + X.X (u n) ω - rightLimit D (u n) ω)) +
        ∑ i ∈ Finset.range n, (e (i + 1) - e i) * post (i + 1) +
        (Real.exp (-(q * (b : ℝ))) - e n) *
          w (riskProcess X x D b ω) +
        ε * B + 2 * K * tail +
        (∑ i ∈ Finset.range n, e i * κ i) := by sorry
