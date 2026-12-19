-- Prove2me | solution 1 for ChoresWMMS.multiscale_dual_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:45:25.035624+00:00
-- url     : https://prove2.me/submissions/8c02797a-9d32-4e30-96c3-f41704019e43

import Theorems.hex_88.hex_cf.Thm_ChoresWMMS_pointwise_price_inequality
import Theorems.hex_ff.hex_8b.Thm_ChoresWMMS_multiscale_chore_bound

open Finset MeasureTheory ChoresWMMS

namespace MDB

lemma sum_lint_le {ι α : Type} [MeasurableSpace α] {μ : Measure α} (s : Finset ι)
    (f : ι → α → ENNReal) :
    ∑ i ∈ s, ∫⁻ a, f i a ∂μ ≤ ∫⁻ a, ∑ i ∈ s, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simp_rw [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

lemma ofReal_sum_le {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ENNReal.ofReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)

lemma lint_exp_lt (l : ℝ) (hl : 0 ≤ l) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x * (if Real.exp x < l then 1 else 0))
      = ENNReal.ofReal l := by
  rcases hl.lt_or_eq with hl | hl
  · have hset : ∀ x, ENNReal.ofReal (Real.exp x * (if Real.exp x < l then 1 else 0))
        = (Set.Iio (Real.log l)).indicator (fun x => ENNReal.ofReal (Real.exp x)) x := by
      intro x
      by_cases h : Real.exp x < l
      · have : x < Real.log l := by rwa [Real.lt_log_iff_exp_lt hl]
        rw [if_pos h, mul_one, Set.indicator_of_mem (show x ∈ Set.Iio (Real.log l) from this)]
      · have : ¬ x < Real.log l := by rwa [Real.lt_log_iff_exp_lt hl]
        rw [if_neg h, mul_zero, Set.indicator_of_notMem (show x ∉ Set.Iio (Real.log l) from this)]
        simp
    simp_rw [hset]
    rw [lintegral_indicator measurableSet_Iio, ← ofReal_integral_eq_lintegral_ofReal]
    · rw [← integral_Iic_eq_integral_Iio, integral_exp_Iic, Real.exp_log hl]
    · exact (integrableOn_exp_Iic (Real.log l)).mono_set Set.Iio_subset_Iic_self
    · exact Filter.Eventually.of_forall fun x => (Real.exp_pos x).le
  · rw [← hl]
    have : ∀ x : ℝ, ENNReal.ofReal (Real.exp x * (if Real.exp x < 0 then 1 else 0)) = 0 := by
      intro x; rw [if_neg (not_lt.mpr (Real.exp_pos x).le)]; simp
    simp_rw [this]; simp

end MDB

open MDB

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    (w : N → ℝ) (hw : ∀ i, 0 < w i) (c : N → M → ℝ) (hc : ∀ i h, 0 ≤ c i h)
    (hpack : ∀ i, ∃ B : M → N, ∀ j, ∑ h ∈ univ.filter (fun h => B h = j), c i h ≤ w j)
    (ρ r : ℝ) (hρ : 1 < ρ) (hρr : ρ < r) (lam : N → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (p : M → ℝ) (hp : ∀ h, 0 ≤ p h)
    (hdual : ∀ i h, c i h ≤ ρ * w i → p h ≤ lam i * c i h) :
    (∑ h, p h) * ((1 + Real.log ρ) / ρ - 1 / r)
      ≤ (1 + Real.log (r / ρ)) * ∑ i, lam i * w i := by
  classical
  have hρ0 : 0 < ρ := by linarith
  have hr0 : 0 < r := by linarith
  -- the profile ω
  set ω : ℝ → ℝ := fun t =>
    (((univ.filter (fun i => lam i ≤ t)).sup (fun i => (w i).toNNReal) : NNReal) : ℝ) with hω
  have hω0 : ∀ t, 0 ≤ ω t := fun t => NNReal.coe_nonneg _
  have hωmono : Monotone ω := by
    intro a b hab
    simp only [hω]
    exact_mod_cast Finset.sup_mono (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; linarith)
  have hωle : ∀ t j, lam j ≤ t → w j ≤ ω t := by
    intro t j hj
    simp only [hω]
    have h1 : (w j).toNNReal ≤ (univ.filter (fun i => lam i ≤ t)).sup (fun i => (w i).toNNReal) :=
      Finset.le_sup (f := fun i => (w i).toNNReal) (by simp [hj])
    have h2 : ((w j).toNNReal : ℝ) = w j := Real.coe_toNNReal _ (hw j).le
    rw [← h2]; exact_mod_cast h1
  have hωex : ∀ t, (∃ j, lam j ≤ t) → ∃ a, lam a ≤ t ∧ ω t = w a := by
    rintro t ⟨j, hj⟩
    obtain ⟨a, ha, heq⟩ := Finset.exists_mem_eq_sup (univ.filter (fun i => lam i ≤ t))
      ⟨j, by simp [hj]⟩ (fun i => (w i).toNNReal)
    refine ⟨a, by simpa using ha, ?_⟩
    simp only [hω]; rw [heq]; exact Real.coe_toNNReal _ (hw a).le
  have hωzero : ∀ t, (∀ j, t < lam j) → ω t = 0 := by
    intro t ht
    simp only [hω]
    have : univ.filter (fun i => lam i ≤ t) = ∅ := by
      ext i; simp [not_le.mpr (ht i)]
    rw [this]; simp
  -- Φ
  set Φ : ℝ → ℝ := fun x => Real.exp x * ω (Real.exp x) with hΦ
  have hΦnn : ∀ x, 0 ≤ Φ x := fun x => mul_nonneg (Real.exp_pos x).le (hω0 _)
  have hΦmono : Monotone Φ := by
    intro a b hab
    exact mul_le_mul (Real.exp_le_exp.mpr hab) (hωmono (Real.exp_le_exp.mpr hab)) (hω0 _)
      (Real.exp_pos _).le
  have hΦgrow : ∀ x d, 0 ≤ d → Real.exp d * Φ x ≤ Φ (x + d) := by
    intro x d hd
    simp only [hΦ]
    rw [Real.exp_add, ← mul_assoc, mul_comm (Real.exp d) (Real.exp x)]
    exact mul_le_mul_of_nonneg_left
      (hωmono (le_mul_of_one_le_right (Real.exp_pos x).le (Real.one_le_exp hd))) (by positivity)
  -- g ≥ 0
  set g : M → ℝ → ℝ → ℝ := fun h σ x =>
    p h * (if Real.exp σ * Φ x < p h then 1 else 0) - max (p h - ρ * Φ (x + σ)) 0 with hg
  have hg0 : ∀ h σ x, 0 ≤ σ → 0 ≤ g h σ x := by
    intro h σ x hσ
    simp only [hg]
    by_cases ha : Real.exp σ * Φ x < p h
    · rw [if_pos ha, mul_one]
      have : max (p h - ρ * Φ (x + σ)) 0 ≤ p h :=
        max_le (by nlinarith [hΦnn (x + σ)]) (hp h)
      linarith
    · push Not at ha
      have h1 := hΦgrow x σ hσ
      have h2 : Φ (x + σ) ≤ ρ * Φ (x + σ) := by nlinarith [hΦnn (x + σ)]
      rw [if_neg (not_lt.mpr ha), max_eq_right (by linarith)]
      simp
  -- pointwise (13) in log coordinates
  set W := ∑ i, lam i * w i with hW
  have h13 : ∀ σ x, 0 ≤ σ → ∑ h, g h σ x
      ≤ Real.exp (x + σ) * ∑ j ∈ univ.filter (fun j => Real.exp x < lam j), w j := by
    intro σ x hσ
    set t := Real.exp x with ht
    set u := Real.exp (x + σ) with hu
    have hu0 : 0 < u := Real.exp_pos _
    have htu : t ≤ u := Real.exp_le_exp.mpr (by linarith)
    have huσ : Real.exp σ * Φ x = u * ω t := by
      simp only [hΦ, hu, ht, Real.exp_add]; ring
    have hΦu : Φ (x + σ) = u * ω u := by simp only [hΦ, hu]
    by_cases hex : ∃ j, lam j ≤ u
    · obtain ⟨a, ha, hωa⟩ := hωex u hex
      have hΩa : ω t ≤ w a := hωa ▸ hωmono htu
      have hP := pointwise_price_inequality w hw c hc hpack ρ hρ lam p hp hdual t u (ω t) hu0
        (fun j hj => hωle t j hj) a ha hΩa
      refine le_trans (le_of_eq ?_) hP
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      simp only [hg, huσ, hΦu, hωa]
      rw [show ρ * (u * w a) = ρ * u * w a by ring]
      by_cases hz : u * ω t < p h
      · rw [if_pos hz, if_pos hz, max_eq_left (show 0 ≤ p h - u * ω t by linarith)]; push_cast; ring
      · rw [if_neg hz, if_neg hz, max_eq_right (show p h - u * ω t ≤ 0 by linarith)]; push_cast; ring
    · push Not at hex
      have hωu : ω u = 0 := hωzero u hex
      have hωt : ω t = 0 := le_antisymm (hωu ▸ hωmono htu) (hω0 t)
      have hzero : ∀ h, g h σ x = 0 := by
        intro h
        simp only [hg, huσ, hΦu, hωu, hωt, mul_zero, sub_zero]
        by_cases hph : 0 < p h
        · rw [if_pos hph, max_eq_left (hp h)]; ring
        · have : p h = 0 := le_antisymm (not_lt.mp hph) (hp h)
          rw [this]; simp
      rw [Finset.sum_congr rfl (fun h _ => hzero h), Finset.sum_const_zero]
      exact mul_nonneg hu0.le (Finset.sum_nonneg fun j _ => (hw j).le)
  -- per-scale integrated bound
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => mul_nonneg (hlam i) (hw i).le
  have hscale : ∀ σ, 0 ≤ σ →
      ∑ h, ∫⁻ x, ENNReal.ofReal (g h σ x) ≤ ENNReal.ofReal (Real.exp σ * W) := by
    intro σ hσ
    have hnnj : ∀ j x, 0 ≤ Real.exp σ * w j * (Real.exp x * (if Real.exp x < lam j then 1 else 0)) :=
      fun j x => mul_nonneg (mul_nonneg (Real.exp_pos σ).le (hw j).le)
        (mul_nonneg (Real.exp_pos x).le (by split_ifs <;> norm_num))
    calc ∑ h, ∫⁻ x, ENNReal.ofReal (g h σ x) ≤ ∫⁻ x, ∑ h, ENNReal.ofReal (g h σ x) :=
          sum_lint_le _ _
      _ = ∫⁻ x, ENNReal.ofReal (∑ h, g h σ x) := by
          congr 1; funext x; rw [ENNReal.ofReal_sum_of_nonneg (fun h _ => hg0 h σ x hσ)]
      _ ≤ ∫⁻ x, ∑ j, ENNReal.ofReal (Real.exp σ * w j)
            * ENNReal.ofReal (Real.exp x * (if Real.exp x < lam j then 1 else 0)) := by
          refine lintegral_mono fun x => ?_
          have hrw : Real.exp (x + σ) * ∑ j ∈ univ.filter (fun j => Real.exp x < lam j), w j
              = ∑ j, Real.exp σ * w j * (Real.exp x * (if Real.exp x < lam j then 1 else 0)) := by
            rw [Finset.sum_filter, Finset.mul_sum, Real.exp_add]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> ring
          calc ENNReal.ofReal (∑ h, g h σ x)
              ≤ ENNReal.ofReal (Real.exp (x + σ)
                  * ∑ j ∈ univ.filter (fun j => Real.exp x < lam j), w j) :=
                ENNReal.ofReal_le_ofReal (h13 σ x hσ)
            _ = _ := by
                rw [hrw, ENNReal.ofReal_sum_of_nonneg (fun j _ => hnnj j x)]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos σ).le (hw j).le)]
      _ = ∑ j, ENNReal.ofReal (Real.exp σ * w j) * ENNReal.ofReal (lam j) := by
          rw [lintegral_finsetSum]
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lint_exp_lt (lam j) (hlam j)]
          · intro j _
            exact measurable_const.mul ((Real.measurable_exp.mul (Measurable.ite
              (measurableSet_lt Real.measurable_exp measurable_const) measurable_const
              measurable_const)).ennreal_ofReal)
      _ = ENNReal.ofReal (Real.exp σ * W) := by
          rw [hW, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun j _ =>
            mul_nonneg (Real.exp_pos σ).le (mul_nonneg (hlam j) (hw j).le))]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos σ).le (hw j).le)]
          congr 1; ring
  set lρ := Real.log ρ with hlρ
  set lr := Real.log r with hlr
  have hlρ0 : 0 < lρ := Real.log_pos hρ
  have hle : lρ ≤ lr := Real.log_le_log hρ0 hρr.le
  have hexplr : Real.exp lr = r := Real.exp_log hr0
  set κ := (1 + lρ) / ρ - 1 / r with hκ
  have hchore : ∀ h, ENNReal.ofReal (p h * κ) ≤
      (∫⁻ σ in Set.Icc lρ lr, ENNReal.ofReal (Real.exp (-σ)) * ∫⁻ x, ENNReal.ofReal (g h σ x))
        + ENNReal.ofReal (1 / r) * ∫⁻ x, ENNReal.ofReal (g h lr x) := by
    intro h
    by_cases hph : 0 < p h
    · have hhigh : ∃ x, p h ≤ ρ * Φ x := by
        obtain ⟨i0⟩ := (inferInstance : Nonempty N)
        set Λ := ∑ i, lam i with hΛdef
        have hΛ : lam i0 ≤ Λ := Finset.single_le_sum (fun i _ => hlam i) (Finset.mem_univ i0)
        have hwi0 := hw i0
        have hΛ0 : 0 ≤ Λ := Finset.sum_nonneg fun i _ => hlam i
        have hq0 : 0 ≤ p h / (ρ * w i0) := by positivity
        set T := Λ + p h / (ρ * w i0) + 1 with hT
        have hT0 : 0 < T := by positivity
        refine ⟨Real.log T, ?_⟩
        simp only [hΦ, Real.exp_log hT0]
        have hωT : w i0 ≤ ω T := hωle T i0 (by rw [hT]; linarith)
        have h1 : p h / (ρ * w i0) ≤ T := by rw [hT]; linarith
        have h2 : p h = ρ * (p h / (ρ * w i0)) * w i0 := by field_simp
        calc p h = ρ * (p h / (ρ * w i0)) * w i0 := h2
          _ ≤ ρ * T * ω T :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hρ0.le) hωT hwi0.le (by positivity)
          _ = ρ * (T * ω T) := by ring
      exact multiscale_chore_bound Φ hΦmono hΦnn hΦgrow (p h) ρ r hph hρ hρr hhigh
    · have : p h = 0 := le_antisymm (not_lt.mp hph) (hp h)
      rw [this, zero_mul, ENNReal.ofReal_zero]
      positivity
  have hsumκ : ENNReal.ofReal ((∑ h, p h) * κ) ≤ ∑ h, ENNReal.ofReal (p h * κ) := by
    rw [Finset.sum_mul]; exact ofReal_sum_le _ _
  have hstep : ∑ h, ((∫⁻ σ in Set.Icc lρ lr, ENNReal.ofReal (Real.exp (-σ))
        * ∫⁻ x, ENNReal.ofReal (g h σ x)) + ENNReal.ofReal (1 / r) * ∫⁻ x, ENNReal.ofReal (g h lr x))
      ≤ (∫⁻ σ in Set.Icc lρ lr, ENNReal.ofReal (Real.exp (-σ)) * ∑ h, ∫⁻ x, ENNReal.ofReal (g h σ x))
        + ENNReal.ofReal (1 / r) * ∑ h, ∫⁻ x, ENNReal.ofReal (g h lr x) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add ?_ le_rfl
    calc ∑ h, ∫⁻ σ in Set.Icc lρ lr, ENNReal.ofReal (Real.exp (-σ)) * ∫⁻ x, ENNReal.ofReal (g h σ x)
        ≤ ∫⁻ σ in Set.Icc lρ lr, ∑ h, ENNReal.ofReal (Real.exp (-σ))
            * ∫⁻ x, ENNReal.ofReal (g h σ x) := sum_lint_le _ _
      _ = _ := by simp_rw [← Finset.mul_sum]
  have hbound : (∫⁻ σ in Set.Icc lρ lr, ENNReal.ofReal (Real.exp (-σ))
        * ∑ h, ∫⁻ x, ENNReal.ofReal (g h σ x))
        + ENNReal.ofReal (1 / r) * ∑ h, ∫⁻ x, ENNReal.ofReal (g h lr x)
      ≤ ENNReal.ofReal ((1 + Real.log (r / ρ)) * W) := by
    have h1 : (∫⁻ σ in Set.Icc lρ lr, ENNReal.ofReal (Real.exp (-σ))
          * ∑ h, ∫⁻ x, ENNReal.ofReal (g h σ x))
        ≤ ∫⁻ σ in Set.Icc lρ lr, ENNReal.ofReal W := by
      refine setLIntegral_mono' measurableSet_Icc fun σ hσ => ?_
      calc _ ≤ ENNReal.ofReal (Real.exp (-σ)) * ENNReal.ofReal (Real.exp σ * W) := by
            gcongr; exact hscale σ (hlρ0.le.trans hσ.1)
        _ = ENNReal.ofReal W := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add,
              neg_add_cancel, Real.exp_zero, one_mul]
    have h2 : ENNReal.ofReal (1 / r) * ∑ h, ∫⁻ x, ENNReal.ofReal (g h lr x) ≤ ENNReal.ofReal W := by
      calc _ ≤ ENNReal.ofReal (1 / r) * ENNReal.ofReal (Real.exp lr * W) := by
            gcongr; exact hscale lr (hlρ0.le.trans hle)
        _ = ENNReal.ofReal W := by
            rw [hexplr, ← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
    rw [setLIntegral_const, Real.volume_Icc] at h1
    calc _ ≤ ENNReal.ofReal W * ENNReal.ofReal (lr - lρ) + ENNReal.ofReal W := add_le_add h1 h2
      _ = ENNReal.ofReal ((1 + Real.log (r / ρ)) * W) := by
        rw [← ENNReal.ofReal_mul hW0, ← ENNReal.ofReal_add (mul_nonneg hW0 (by linarith)) hW0,
          Real.log_div hr0.ne' hρ0.ne']
        congr 1; ring
  have hfinal := hsumκ.trans ((Finset.sum_le_sum fun h _ => hchore h).trans (hstep.trans hbound))
  have hlog : 0 ≤ Real.log (r / ρ) := Real.log_nonneg (by rw [le_div_iff₀ hρ0]; linarith)
  rwa [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfinal
