-- Prove2me | solution 1 for BOLDSelect.Balance.root_increment_lil_bernoulli_mean
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:07:24.267671+00:00
-- url     : https://prove2.me/submissions/d282f9ef-e37d-40db-a0d7-f30158e62c88

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Theorems.hex_bf.hex_9f.Thm_BOLDSelect_Balance_root_stability_bernoulli
import Theorems.hex_2d.hex_57.Thm_BOLDSelect_Balance_sampleMean_lil_bernoulli
import Theorems.hex_bd.hex_a1.Thm_BOLDSelect_Balance_root_bernoulli

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma lb_exp2 : Real.exp 2 ≤ 8 := by
  have h := Real.exp_one_lt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith [Real.exp_pos 1]

lemma lb_loglog (n : ℕ) (hn : 8 ≤ n) :
    Real.log 2 ≤ Real.log (Real.log n) ∧
      Real.log (Real.log (2 * n)) ≤ 2 * Real.log (Real.log n) := by
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 2 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]; exact lb_exp2.trans hn'
  have h1 : Real.log 2 ≤ Real.log (Real.log n) := Real.log_le_log (by norm_num) hlogn
  refine ⟨h1, ?_⟩
  have hlog2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by linarith)
  have h2 : Real.log (2 * n) ≤ 2 * Real.log n := by
    rw [Real.log_mul (by norm_num) (by linarith)]; linarith
  have h3 : 0 < Real.log (2 * n) := Real.log_pos (by linarith)
  calc Real.log (Real.log (2 * n)) ≤ Real.log (2 * Real.log n) := Real.log_le_log h3 h2
    _ = Real.log 2 + Real.log (Real.log n) := Real.log_mul (by norm_num) (by linarith)
    _ ≤ 2 * Real.log (Real.log n) := by linarith

lemma lb_cmp (sv c : ℝ) (hsv : 0 ≤ sv) (hc : 0 < c) (n N : ℕ) (hn : 8 ≤ n)
    (h1 : c * n ≤ N) (h2 : N ≤ 2 * n) :
    Real.sqrt (2 * sv * Real.log (Real.log N) / N) ≤
      Real.sqrt (4 * sv / c) * Real.sqrt (Real.log (Real.log n) / n) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  have hn' : (0 : ℝ) < n := by
    have : (8 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hN : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) h1
  obtain ⟨hL0, hL2⟩ := lb_loglog n hn
  have hLn : 0 ≤ Real.log (Real.log n) := le_trans (Real.log_nonneg (by norm_num)) hL0
  rcases le_or_gt (Real.log (Real.log N)) 0 with hLN | hLN
  · have : 2 * sv * Real.log (Real.log N) / N ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hLN) hN.le
    exact this.trans (by positivity)
  · have hlogN : 0 < Real.log N := by
      rcases (Real.log_natCast_nonneg N).lt_or_eq with h | h
      · exact h
      · rw [← h, Real.log_zero] at hLN; exact absurd hLN (lt_irrefl 0)
    have hmono : Real.log (Real.log N) ≤ Real.log (Real.log (2 * n)) := by
      apply Real.log_le_log hlogN
      exact Real.log_le_log hN (by exact_mod_cast h2)
    have hLN2 : Real.log (Real.log N) ≤ 2 * Real.log (Real.log n) := hmono.trans hL2
    rw [div_le_iff₀ hN]
    calc 2 * sv * Real.log (Real.log N) ≤ 2 * sv * (2 * Real.log (Real.log n)) := by
          apply mul_le_mul_of_nonneg_left hLN2; positivity
      _ = 4 * sv / c * (Real.log (Real.log n) / n) * (c * n) := by field_simp; ring
      _ ≤ 4 * sv / c * (Real.log (Real.log n) / n) * N := by
          apply mul_le_mul_of_nonneg_left h1; positivity

lemma lb_count_le_add {M : ℕ} (xs : ℕ → Fin M) (z : Fin M) (t n : ℕ) (h : t ≤ n) :
    sampleCount xs n z ≤ sampleCount xs t z + (n - t) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hsucc : sampleCount xs (n + 1) z = sampleCount xs n z + if xs n = z then 1 else 0 := by
      unfold sampleCount
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
      · simp
    rw [hsucc]
    split_ifs <;> omega

lemma lb_count_mono {M : ℕ} (xs : ℕ → Fin M) (z : Fin M) {t n : ℕ} (h : t ≤ n) :
    sampleCount xs t z ≤ sampleCount xs n z := by
  unfold sampleCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

lemma lb_count_le_self {M : ℕ} (xs : ℕ → Fin M) (z : Fin M) (n : ℕ) :
    sampleCount xs n z ≤ n := by
  unfold sampleCount
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma lb_log_diff (a b d : ℝ) (hd : 0 < d) (hda : d ≤ a) (hdb : d ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / d := by
  have ha : 0 < a := lt_of_lt_of_le hd hda
  have hb : 0 < b := lt_of_lt_of_le hd hdb
  have h1 : Real.log a - Real.log b ≤ (a - b) / b := by
    rw [← Real.log_div ha.ne' hb.ne']
    have := Real.log_le_sub_one_of_pos (div_pos ha hb)
    have e : a / b - 1 = (a - b) / b := by field_simp
    linarith
  have h2 : Real.log b - Real.log a ≤ (b - a) / a := by
    rw [← Real.log_div hb.ne' ha.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hb ha)
    have e : b / a - 1 = (b - a) / a := by field_simp
    linarith
  have h3 : (a - b) / b ≤ |a - b| / d := by
    rcases le_total 0 (a - b) with h | h
    · rw [abs_of_nonneg h]; exact div_le_div_of_nonneg_left h hd hdb
    · have : (a - b) / b ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hb.le
      exact this.trans (by positivity)
  have h4 : (b - a) / a ≤ |a - b| / d := by
    rcases le_total 0 (b - a) with h | h
    · rw [abs_sub_comm, abs_of_nonneg h]; exact div_le_div_of_nonneg_left h hd hda
    · have : (b - a) / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg h ha.le
      exact this.trans (by positivity)
  rw [abs_le]; constructor <;> linarith

lemma lb_logit (θ μ δ : ℝ) (hδ : 0 < δ) (h1 : 2 * δ ≤ μ) (h2 : 2 * δ ≤ 1 - μ)
    (hθ : |θ - μ| ≤ δ) :
    (0 < θ ∧ θ < 1) ∧
      |Real.log (θ / (1 - θ)) - Real.log (μ / (1 - μ))| ≤ 2 * |θ - μ| / δ := by
  rw [abs_le] at hθ
  obtain ⟨hθ1, hθ2⟩ := hθ
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  rw [Real.log_div (by linarith) (by linarith), Real.log_div (by linarith) (by linarith)]
  have e1 := lb_log_diff θ μ δ hδ (by linarith) (by linarith)
  have e2 := lb_log_diff (1 - θ) (1 - μ) δ hδ (by linarith) (by linarith)
  rw [show (1 - θ) - (1 - μ) = -(θ - μ) by ring, abs_neg] at e2
  calc |Real.log θ - Real.log (1 - θ) - (Real.log μ - Real.log (1 - μ))|
      = |(Real.log θ - Real.log μ) - (Real.log (1 - θ) - Real.log (1 - μ))| := by ring_nf
    _ ≤ |Real.log θ - Real.log μ| + |Real.log (1 - θ) - Real.log (1 - μ)| := abs_sub _ _
    _ ≤ |θ - μ| / δ + |θ - μ| / δ := add_le_add e1 e2
    _ = 2 * |θ - μ| / δ := by ring

/-- `4 |u - v| ≤ |logit u - logit v|` on `(0,1)`. -/
lemma lc_logit_lower (u v : ℝ) (hu : 0 < u ∧ u < 1) (hv : 0 < v ∧ v < 1) :
    4 * |u - v| ≤ |Real.log (u / (1 - u)) - Real.log (v / (1 - v))| := by
  have key : ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      4 * (b - a) ≤ Real.log (b / (1 - b)) - Real.log (a / (1 - a)) := by
    intro a b ha hab hb1
    set f : ℝ → ℝ := fun t => Real.log t - Real.log (1 - t) with hf
    have hcont : ContinuousOn f (Icc a b) := by
      apply ContinuousOn.sub
      · exact Real.continuousOn_log.mono (fun t ht => by simp; linarith [ht.1])
      · exact (Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
          (fun t ht => by simp; linarith [ht.2])).mono (fun t ht => ht)
    have hder : ∀ t ∈ Ioo a b, HasDerivAt f (1 / t + 1 / (1 - t)) t := by
      intro t ht
      have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log (by linarith [ht.1])
      have h2 : HasDerivAt (fun s => Real.log (1 - s)) ((1 - t)⁻¹ * (-1)) t :=
        (Real.hasDerivAt_log (by linarith [ht.2])).comp t ((hasDerivAt_id t).const_sub 1)
      have := h1.sub h2
      rw [show (1 / t + 1 / (1 - t)) = t⁻¹ - (1 - t)⁻¹ * -1 by ring]
      exact this
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope f (fun t => 1 / t + 1 / (1 - t)) hab hcont
      hder
    have hc0 : 0 < c := by linarith [hc.1]
    have hc1 : c < 1 := by linarith [hc.2]
    have hge : 4 ≤ 1 / c + 1 / (1 - c) := by
      rw [div_add_div _ _ hc0.ne' (by linarith), le_div_iff₀ (by nlinarith)]
      nlinarith [sq_nonneg (2 * c - 1)]
    have hfab : f b - f a = (1 / c + 1 / (1 - c)) * (b - a) := by
      rw [hcd]; field_simp [show b - a ≠ 0 by linarith]
    have e : Real.log (b / (1 - b)) - Real.log (a / (1 - a)) = f b - f a := by
      simp only [hf]
      rw [Real.log_div (by linarith) (by linarith), Real.log_div (by linarith) (by linarith)]
    rw [e, hfab]
    exact mul_le_mul_of_nonneg_right hge (by linarith)
  rcases lt_trichotomy u v with h | h | h
  · have := key u v hu.1 h hv.2
    rw [abs_sub_comm u v, abs_of_pos (by linarith : 0 < v - u)]
    rw [abs_sub_comm]
    exact this.trans (le_abs_self _)
  · subst h; simp
  · have := key v u hv.1 h hu.2
    rw [abs_of_pos (by linarith : 0 < u - v)]
    exact this.trans (le_abs_self _)

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Fin M → ℝ) (hμ : ∀ z, 0 < μ z ∧ μ z < 1)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (x y : Fin M) (c K : ℝ) (hc : 0 < c) (hK : 0 ≤ K) :
    ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ xs : ℕ → Fin M, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      (m : ℝ) ≤ K * Real.sqrt (n * Real.log (Real.log n)) →
      c * n ≤ sampleCount xs n x → c * n ≤ sampleCount xs n y →
      |root Fam (sampleCount xs (n + m)) (sampleMean θ0 (fun z k => W z k ω) xs (n + m)) x y -
        root Fam (sampleCount xs n) (sampleMean θ0 (fun z k => W z k ω) xs n) x y|
        ≤ C * Real.sqrt (Real.log (Real.log n) / n) := by
  classical
  set δ : ℝ := min (min (μ x) (1 - μ x)) (min (μ y) (1 - μ y)) / 2 with hδ
  have hδ0 : 0 < δ := by
    have := hμ x; have := hμ y
    rw [hδ]; apply half_pos; apply lt_min <;> apply lt_min <;> linarith
  have m1 := min_le_left (min (μ x) (1 - μ x)) (min (μ y) (1 - μ y))
  have m2 := min_le_right (min (μ x) (1 - μ x)) (min (μ y) (1 - μ y))
  have m3 := min_le_left (μ x) (1 - μ x)
  have m4 := min_le_right (μ x) (1 - μ x)
  have m5 := min_le_left (μ y) (1 - μ y)
  have m6 := min_le_right (μ y) (1 - μ y)
  have hδx : 2 * δ ≤ μ x ∧ 2 * δ ≤ 1 - μ x := ⟨by rw [hδ]; linarith, by rw [hδ]; linarith⟩
  have hδy : 2 * δ ≤ μ y ∧ 2 * δ ≤ 1 - μ y := ⟨by rw [hδ]; linarith, by rw [hδ]; linarith⟩
  set A : ℝ := 2 * Real.sqrt (4 * (1 / 4) / c) with hA
  have hA0 : 0 < A := by rw [hA]; positivity
  set A' : ℝ := 2 / δ * A with hA'
  have hA'0 : 0 ≤ A' := by positivity
  refine ⟨(2 * A' + K / c * (|Real.log (μ x / (1 - μ x)) - Real.log (μ y / (1 - μ y))| + 2 * A')) / 4, ?_⟩
  have hlil : ∀ᵐ ω ∂P, ∀ z, ∀ᶠ k : ℕ in atTop,
      |(∑ j ∈ Finset.range k, W z j ω) / k - μ z|
        ≤ (1 + 1) * Real.sqrt (Real.log (Real.log k) / (2 * k)) := by
    rw [ae_all_iff]; intro z
    have hinj : Function.Injective (fun k : ℕ => (z, k)) := fun a b h => by simpa using h
    have hlaw : ∀ k, P.map (W z k) =
        ENNReal.ofReal (1 - μ z) • Measure.dirac (0 : ℝ) +
          ENNReal.ofReal (μ z) • Measure.dirac (1 : ℝ) := by
      intro k
      rw [hW.law z k, hFam, min_eq_right (hμ z).2.le, max_eq_right (hμ z).1.le]
    exact sampleMean_lil_bernoulli P (μ z) ⟨(hμ z).1.le, (hμ z).2.le⟩ (W z) (hW.meas z)
      (iIndepFun.precomp (f := fun p : Fin M × ℕ => W p.1 p.2) (g := fun k : ℕ => (z, k)) hinj
        hW.indep) hlaw 1 one_pos
  have hB1 : ∀ᶠ n : ℕ in atTop, K * Real.sqrt (n * Real.log (Real.log n)) ≤ n := by
    have h := Real.isLittleO_log_id_atTop.def (c := 1 / (K ^ 2 + 1)) (by positivity)
    have h' := tendsto_natCast_atTop_atTop.eventually h
    filter_upwards [h', eventually_ge_atTop 8] with n hn hn8
    have hn8' : (8 : ℝ) ≤ n := by exact_mod_cast hn8
    have hlogpos : 0 < Real.log n := Real.log_pos (by linarith)
    simp only [Real.norm_eq_abs, id, abs_of_pos hlogpos, abs_of_pos (by linarith : (0 : ℝ) < n)] at hn
    have hL0 := (lb_loglog n hn8).1
    have hL : 0 ≤ Real.log (Real.log n) := le_trans (Real.log_nonneg (by norm_num)) hL0
    have hLlog : Real.log (Real.log n) ≤ Real.log n := by
      have := Real.log_le_sub_one_of_pos hlogpos; linarith
    have hK2 : K ^ 2 * Real.log (Real.log n) ≤ n := by
      have h1 : K ^ 2 * Real.log (Real.log n) ≤ K ^ 2 * (1 / (K ^ 2 + 1) * n) :=
        mul_le_mul_of_nonneg_left (hLlog.trans hn) (sq_nonneg K)
      have h2 : K ^ 2 * (1 / (K ^ 2 + 1) * n) ≤ n := by
        rw [show K ^ 2 * (1 / (K ^ 2 + 1) * n) = (K ^ 2 / (K ^ 2 + 1)) * n by ring]
        apply mul_le_of_le_one_left (by linarith)
        rw [div_le_one (by positivity)]; linarith
      linarith
    calc K * Real.sqrt (n * Real.log (Real.log n))
        = Real.sqrt (K ^ 2 * (n * Real.log (Real.log n))) := by
          rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK]
      _ ≤ Real.sqrt ((n : ℝ) ^ 2) := by
          apply Real.sqrt_le_sqrt
          have : 0 ≤ (n : ℝ) := by linarith
          nlinarith
      _ = n := Real.sqrt_sq (by linarith)
  have hB2 : ∀ᶠ n : ℕ in atTop, A * Real.sqrt (Real.log (Real.log n) / n) ≤ δ := by
    have h := Real.isLittleO_log_id_atTop.def (c := δ ^ 2 / A ^ 2) (by positivity)
    have h' := tendsto_natCast_atTop_atTop.eventually h
    filter_upwards [h', eventually_ge_atTop 8] with n hn hn8
    have hn8' : (8 : ℝ) ≤ n := by exact_mod_cast hn8
    have hnpos : (0 : ℝ) < n := by linarith
    have hlogpos : 0 < Real.log n := Real.log_pos (by linarith)
    simp only [Real.norm_eq_abs, id, abs_of_pos hlogpos, abs_of_pos hnpos] at hn
    have hLlog : Real.log (Real.log n) ≤ Real.log n := by
      have := Real.log_le_sub_one_of_pos hlogpos; linarith
    have hq : Real.log (Real.log n) / n ≤ (δ / A) ^ 2 := by
      rw [div_le_iff₀ hnpos, div_pow]; linarith
    have := Real.sqrt_le_sqrt hq
    rw [Real.sqrt_sq (by positivity)] at this
    calc A * Real.sqrt (Real.log (Real.log n) / n) ≤ A * (δ / A) :=
          mul_le_mul_of_nonneg_left this hA0.le
      _ = δ := by field_simp
  filter_upwards [hlil] with ω hω xs
  obtain ⟨kx, hkx⟩ := eventually_atTop.1 (hω x)
  obtain ⟨ky, hky⟩ := eventually_atTop.1 (hω y)
  have hcn : ∀ᶠ n : ℕ in atTop, ((max kx ky : ℕ) : ℝ) ≤ c * n :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc).eventually_ge_atTop _
  filter_upwards [hB1, hB2, hcn, eventually_ge_atTop 8] with n hB hB2n hcn hn8 m hm hNx hNy
  have hn8' : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hnpos : (0 : ℝ) < n := by linarith
  have hcnpos : 0 < c * n := by positivity
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmn : m ≤ n := by exact_mod_cast hm.trans hB
  set L := Real.log (Real.log n) with hLdef
  set R := Real.sqrt (L / n) with hRdef
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR1 : R ≤ 1 := by
    rw [hRdef, Real.sqrt_le_one]
    rw [div_le_one hnpos]
    have hlogpos : 0 < Real.log n := Real.log_pos (by linarith)
    have h1 := Real.log_le_sub_one_of_pos hlogpos
    have h2 := Real.log_le_sub_one_of_pos hnpos
    linarith
  have key : ∀ z, (z = x ∨ z = y) → ∀ t, n ≤ t → t ≤ n + m →
      |sampleMean θ0 (fun z k => W z k ω) xs t z - μ z| ≤ A * R := by
    intro z hz t ht1 ht2
    have hcz : c * n ≤ sampleCount xs t z := by
      have hmono : (sampleCount xs n z : ℝ) ≤ sampleCount xs t z := by
        exact_mod_cast lb_count_mono xs z ht1
      rcases hz with rfl | rfl
      · exact hNx.trans hmono
      · exact hNy.trans hmono
    have hN2 : sampleCount xs t z ≤ 2 * n := (lb_count_le_self xs z t).trans (by omega)
    have hNpos : (0 : ℝ) < sampleCount xs t z := lt_of_lt_of_le hcnpos hcz
    have hN0 : sampleCount xs t z ≠ 0 := by
      intro h; rw [h] at hNpos; simp at hNpos
    have hbound : |(∑ j ∈ Finset.range (sampleCount xs t z), W z j ω) / (sampleCount xs t z : ℝ)
        - μ z| ≤ (1 + 1) * Real.sqrt (Real.log (Real.log (sampleCount xs t z))
          / (2 * (sampleCount xs t z : ℝ))) := by
      have hge : ((max kx ky : ℕ) : ℝ) ≤ sampleCount xs t z := hcn.trans hcz
      have hge' : max kx ky ≤ sampleCount xs t z := by exact_mod_cast hge
      rcases hz with rfl | rfl
      · exact hkx _ ((le_max_left _ _).trans hge')
      · exact hky _ ((le_max_right _ _).trans hge')
    rw [sampleMean, if_neg hN0]
    refine hbound.trans ?_
    have h1 := lb_cmp (1 / 4) c (by norm_num) hc n (sampleCount xs t z) hn8 hcz hN2
    have e : Real.log (Real.log (sampleCount xs t z)) / (2 * (sampleCount xs t z : ℝ)) =
        2 * (1 / 4) * Real.log (Real.log (sampleCount xs t z)) / (sampleCount xs t z : ℝ) := by
      field_simp; ring
    rw [e, hA]
    calc (1 + 1) * Real.sqrt (2 * (1 / 4) * Real.log (Real.log (sampleCount xs t z))
          / (sampleCount xs t z : ℝ))
        ≤ 2 * (Real.sqrt (4 * (1 / 4) / c) * R) := by
          rw [one_add_one_eq_two]; exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 2 * Real.sqrt (4 * (1 / 4) / c) * R := by ring
  have hxn : 0 < sampleCount xs n x := by
    have : (0 : ℝ) < sampleCount xs n x := lt_of_lt_of_le hcnpos hNx
    exact_mod_cast this
  have hyn : 0 < sampleCount xs n y := by
    have : (0 : ℝ) < sampleCount xs n y := lt_of_lt_of_le hcnpos hNy
    exact_mod_cast this
  set θ := sampleMean θ0 (fun z k => W z k ω) xs n with hθ
  set θ' := sampleMean θ0 (fun z k => W z k ω) xs (n + m) with hθ'
  have kxn := key x (Or.inl rfl) n le_rfl (by omega)
  have kyn := key y (Or.inr rfl) n le_rfl (by omega)
  have kxm := key x (Or.inl rfl) (n + m) (by omega) le_rfl
  have kym := key y (Or.inr rfl) (n + m) (by omega) le_rfl
  obtain ⟨ixn, lxn⟩ := lb_logit (θ x) (μ x) δ hδ0 hδx.1 hδx.2 (kxn.trans hB2n)
  obtain ⟨iyn, lyn⟩ := lb_logit (θ y) (μ y) δ hδ0 hδy.1 hδy.2 (kyn.trans hB2n)
  obtain ⟨ixm, lxm⟩ := lb_logit (θ' x) (μ x) δ hδ0 hδx.1 hδx.2 (kxm.trans hB2n)
  obtain ⟨iym, lym⟩ := lb_logit (θ' y) (μ y) δ hδ0 hδy.1 hδy.2 (kym.trans hB2n)
  have hstab := root_stability_bernoulli Fam hFam (sampleCount xs n) (sampleCount xs (n + m))
    θ θ' x y ixn iyn ixm iym hxn hyn (lb_count_mono xs x (by omega)) (lb_count_mono xs y (by omega))
  have hcv : ∀ (t μ0 : ℝ), |t - μ0| ≤ A * R → 2 * |t - μ0| / δ ≤ A' * R := by
    intro t μ0 h
    rw [hA', div_le_iff₀ hδ0]
    have : 2 * |t - μ0| ≤ 2 * (A * R) := by linarith
    calc 2 * |t - μ0| ≤ 2 * (A * R) := this
      _ = 2 / δ * A * R * δ := by field_simp
  have hmax : max |Real.log (θ' x / (1 - θ' x)) - Real.log (θ x / (1 - θ x))| |Real.log (θ' y / (1 - θ' y)) - Real.log (θ y / (1 - θ y))| ≤ 2 * A' * R := by
    apply max_le
    · have := abs_sub_le (Real.log (θ' x / (1 - θ' x))) (Real.log (μ x / (1 - μ x))) (Real.log (θ x / (1 - θ x)))
      rw [abs_sub_comm (Real.log (μ x / (1 - μ x)))] at this
      have a1 := hcv _ _ kxm; have a2 := hcv _ _ kxn
      linarith
    · have := abs_sub_le (Real.log (θ' y / (1 - θ' y))) (Real.log (μ y / (1 - μ y))) (Real.log (θ y / (1 - θ y)))
      rw [abs_sub_comm (Real.log (μ y / (1 - μ y)))] at this
      have a1 := hcv _ _ kym; have a2 := hcv _ _ kyn
      linarith
  have hdx : ((sampleCount xs (n + m) x : ℝ) - sampleCount xs n x) ≤ m := by
    have h' : (sampleCount xs (n + m) x : ℝ) ≤ sampleCount xs n x + m := by
      have := lb_count_le_add xs x n (n + m) (by omega)
      exact_mod_cast (show sampleCount xs (n + m) x ≤ sampleCount xs n x + m by omega)
    linarith
  have hdy : ((sampleCount xs (n + m) y : ℝ) - sampleCount xs n y) ≤ m := by
    have h' : (sampleCount xs (n + m) y : ℝ) ≤ sampleCount xs n y + m := by
      have := lb_count_le_add xs y n (n + m) (by omega)
      exact_mod_cast (show sampleCount xs (n + m) y ≤ sampleCount xs n y + m by omega)
    linarith
  have hdx0 : 0 ≤ ((sampleCount xs (n + m) x : ℝ) - sampleCount xs n x) := by
    have : (sampleCount xs n x : ℝ) ≤ sampleCount xs (n + m) x := by
      exact_mod_cast lb_count_mono xs x (by omega)
    linarith
  have hdy0 : 0 ≤ ((sampleCount xs (n + m) y : ℝ) - sampleCount xs n y) := by
    have : (sampleCount xs n y : ℝ) ≤ sampleCount xs (n + m) y := by
      exact_mod_cast lb_count_mono xs y (by omega)
    linarith
  set F := (((sampleCount xs (n + m) x : ℝ) - sampleCount xs n x) +
      ((sampleCount xs (n + m) y : ℝ) - sampleCount xs n y)) /
      ((sampleCount xs n x : ℝ) + sampleCount xs n y) with hF
  have hden : 2 * (c * n) ≤ (sampleCount xs n x : ℝ) + sampleCount xs n y := by linarith
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  have hFle : F ≤ K / c * R := by
    have h1 : F ≤ m / (c * n) := by
      have hnum : ((sampleCount xs (n + m) x : ℝ) - sampleCount xs n x) +
          ((sampleCount xs (n + m) y : ℝ) - sampleCount xs n y) ≤ 2 * m := by linarith
      have := div_le_div₀ (by positivity) hnum (by positivity) hden
      rw [hF]
      refine this.trans (le_of_eq ?_)
      rw [mul_div_mul_left _ _ (two_ne_zero)]
    have h2 : (m : ℝ) / (c * n) ≤ K * Real.sqrt (n * L) / (c * n) :=
      div_le_div_of_nonneg_right hm hcnpos.le
    have h3 : Real.sqrt (n * L) = n * R := by
      rw [hRdef, show (n : ℝ) * L = (n : ℝ) ^ 2 * (L / n) by field_simp,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnpos.le]
    rw [h3] at h2
    have h4 : K * (n * R) / (c * n) = K / c * R := by field_simp
    linarith
  have hθxy : |Real.log (θ x / (1 - θ x)) - Real.log (θ y / (1 - θ y))| ≤ |Real.log (μ x / (1 - μ x)) - Real.log (μ y / (1 - μ y))| + 2 * A' := by
    have e : Real.log (θ x / (1 - θ x)) - Real.log (θ y / (1 - θ y)) =
        (Real.log (θ x / (1 - θ x)) - Real.log (μ x / (1 - μ x))) + (Real.log (μ x / (1 - μ x)) - Real.log (μ y / (1 - μ y))) - (Real.log (θ y / (1 - θ y)) - Real.log (μ y / (1 - μ y))) := by ring
    rw [e]
    have := abs_sub (Real.log (θ x / (1 - θ x)) - Real.log (μ x / (1 - μ x)) + (Real.log (μ x / (1 - μ x)) - Real.log (μ y / (1 - μ y)))) (Real.log (θ y / (1 - θ y)) - Real.log (μ y / (1 - μ y)))
    have := abs_add_le (Real.log (θ x / (1 - θ x)) - Real.log (μ x / (1 - μ x))) (Real.log (μ x / (1 - μ x)) - Real.log (μ y / (1 - μ y)))
    have a1 := hcv _ _ kxn; have a2 := hcv _ _ kyn
    have hAR : A' * R ≤ A' := mul_le_of_le_one_right hA'0 hR1
    linarith
  have hlog : |Real.log (root Fam (sampleCount xs (n + m)) θ' x y /
        (1 - root Fam (sampleCount xs (n + m)) θ' x y)) -
      Real.log (root Fam (sampleCount xs n) θ x y / (1 - root Fam (sampleCount xs n) θ x y))| ≤
      (2 * A' + K / c * (|Real.log (μ x / (1 - μ x)) - Real.log (μ y / (1 - μ y))| + 2 * A')) * R := by
   calc _ ≤ max |Real.log (θ' x / (1 - θ' x)) - Real.log (θ x / (1 - θ x))|
          |Real.log (θ' y / (1 - θ' y)) - Real.log (θ y / (1 - θ y))| +
        F * |Real.log (θ x / (1 - θ x)) - Real.log (θ y / (1 - θ y))| := hstab
    _ ≤ 2 * A' * R + K / c * R *
          (|Real.log (μ x / (1 - μ x)) - Real.log (μ y / (1 - μ y))| + 2 * A') := by
        apply add_le_add hmax
        exact mul_le_mul hFle hθxy (abs_nonneg _) (by positivity)
    _ = _ := by ring
  have hsig : ∀ L : ℝ, 0 < 1 / (1 + Real.exp (-L)) ∧ 1 / (1 + Real.exp (-L)) < 1 := by
    intro L
    have he := Real.exp_pos (-L)
    exact ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩
  have hu : 0 < root Fam (sampleCount xs n) θ x y ∧ root Fam (sampleCount xs n) θ x y < 1 := by
    rw [root_bernoulli Fam hFam (sampleCount xs n) θ x y hxn hyn ixn iyn]; exact hsig _
  have hu' : 0 < root Fam (sampleCount xs (n + m)) θ' x y ∧
      root Fam (sampleCount xs (n + m)) θ' x y < 1 := by
    rw [root_bernoulli Fam hFam (sampleCount xs (n + m)) θ' x y
      (lt_of_lt_of_le hxn (lb_count_mono xs x (by omega)))
      (lt_of_lt_of_le hyn (lb_count_mono xs y (by omega))) ixm iym]; exact hsig _
  have h4 := lc_logit_lower _ _ hu' hu
  have : 4 * |root Fam (sampleCount xs (n + m)) θ' x y - root Fam (sampleCount xs n) θ x y| ≤
      (2 * A' + K / c * (|Real.log (μ x / (1 - μ x)) - Real.log (μ y / (1 - μ y))| + 2 * A')) * R :=
    h4.trans hlog
  rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  linarith


