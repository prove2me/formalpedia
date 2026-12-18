-- Prove2me | solution 1 for OracleDistill.lemma_23
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:12:39.590054+00:00
-- url     : https://prove2.me/submissions/7959ddb3-2397-4c8e-9a53-ed2a90238440

import Mathlib
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Theorems.hex_c8.hex_e5.Thm_OracleDistill_lemma_7

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable

namespace L22

open Real

/-- The real binary relative entropy `D(l‖q)` in bits. -/
noncomputable def dq (q l : ℝ) : ℝ := l * logb 2 (l / q) + (1 - l) * logb 2 ((1 - l) / (1 - q))

lemma klB_eq (l p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : klB l p = ((dq p l : ℝ) : EReal) := by
  unfold klB klTerm dq
  have hp0' : p ≠ 0 := hp0.ne'
  have hp1' : 1 - p ≠ 0 := by linarith
  by_cases h0 : l = 0
  · subst h0; simp [hp1']
  · by_cases h1 : 1 - l = 0
    · rw [if_neg h0, if_neg hp0', if_pos h1, h1]
      simp
    · rw [if_neg h0, if_neg hp0', if_neg h1, if_neg hp1']
      rfl

/-- `D(l‖q) ln 2 = l ln l + (1-l) ln(1-l) − l ln q − (1-l) ln(1-q)` on `[0,1]`. -/
lemma dq_eq (q l : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    dq q l = (l * log l + (1 - l) * log (1 - l) - l * log q - (1 - l) * log (1 - q)) / log 2 := by
  unfold dq logb
  by_cases h0 : l = 0
  · subst h0; simp
  by_cases h1 : 1 - l = 0
  · rw [h1]; simp
    have : l = 1 := by linarith
    subst this; simp
  rw [log_div h0 hq0.ne', log_div h1 (by linarith)]
  ring

lemma dq_self (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) : dq q q = 0 := by
  unfold dq
  rw [div_self hq0.ne', div_self (by linarith : (1 - q) ≠ 0)]
  simp

lemma dq_nonneg (q l : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    0 ≤ dq q l := by
  rw [dq_eq q l hq0 hq1]
  apply div_nonneg _ (log_nonneg (by norm_num))
  -- `l log(q/l) + (1-l) log((1-q)/(1-l)) ≤ 0`
  have h1 : l * log l - l * log q ≥ l - q := by
    rcases eq_or_lt_of_le hl0 with h | h
    · subst h; simp; linarith
    · have := log_le_sub_one_of_pos (div_pos hq0 h)
      rw [log_div hq0.ne' h.ne'] at this
      have := mul_le_mul_of_nonneg_left this h.le
      have e : l * (q / l - 1) = q - l := by field_simp
      nlinarith
  have h2 : (1 - l) * log (1 - l) - (1 - l) * log (1 - q) ≥ (1 - l) - (1 - q) := by
    rcases eq_or_lt_of_le (by linarith : (0 : ℝ) ≤ 1 - l) with h | h
    · rw [← h]; simp; linarith
    · have := log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < 1 - q) h)
      rw [log_div (by linarith) h.ne'] at this
      have := mul_le_mul_of_nonneg_left this h.le
      have e : (1 - l) * ((1 - q) / (1 - l) - 1) = (1 - q) - (1 - l) := by field_simp
      nlinarith
  nlinarith

/-- Convexity of `D(·‖q)` on `[0,1]`. -/
lemma dq_convex (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    ConvexOn ℝ (Set.Icc 0 1) (dq q) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hc := Real.convexOn_mul_log.2
  have h1 := hc (Set.mem_Ici.mpr hx.1) (Set.mem_Ici.mpr hy.1) ha hb hab
  have h2 := hc (Set.mem_Ici.mpr (by linarith [hx.2] : (0 : ℝ) ≤ 1 - x))
    (Set.mem_Ici.mpr (by linarith [hy.2] : (0 : ℝ) ≤ 1 - y)) ha hb hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  have e : a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) := by
    have : b = 1 - a := by linarith
    subst this; ring
  rw [e] at h2
  rw [dq_eq q _ hq0 hq1, dq_eq q _ hq0 hq1, dq_eq q _ hq0 hq1]
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  rw [mul_div_assoc', mul_div_assoc', ← add_div, div_le_div_iff_of_pos_right hl2]
  have : b = 1 - a := by linarith
  subst this
  nlinarith

/-- `D(·‖q)` is nondecreasing on `[q, 1]`. -/
lemma dq_mono_right (q l l' : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hql : q ≤ l) (hll : l ≤ l')
    (hl1 : l' ≤ 1) : dq q l ≤ dq q l' := by
  rcases eq_or_lt_of_le (hql.trans hll) with h | h
  · have : l = l' := by linarith
    rw [this]
  · set θ := (l' - l) / (l' - q) with hθ
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
    have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one (by linarith)]; linarith
    have hl : l = θ * q + (1 - θ) * l' := by rw [hθ]; field_simp; ring
    have hconv := (dq_convex q hq0 hq1).2 (⟨hq0.le, hq1.le⟩ : q ∈ Set.Icc (0 : ℝ) 1)
      (⟨by linarith, hl1⟩ : l' ∈ Set.Icc (0 : ℝ) 1) hθ0 (by linarith : (0 : ℝ) ≤ 1 - θ)
      (by ring)
    simp only [smul_eq_mul] at hconv
    rw [← hl, dq_self q hq0 hq1] at hconv
    have := dq_nonneg q l' hq0 hq1 (by linarith) hl1
    nlinarith

/-- `D(·‖q)` is nonincreasing on `[0, q]`. -/
lemma dq_mono_left (q l l' : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hl0 : 0 ≤ l) (hll : l ≤ l')
    (hlq : l' ≤ q) : dq q l' ≤ dq q l := by
  rcases eq_or_lt_of_le (hll.trans hlq) with h | h
  · have : l = l' := by linarith
    rw [this]
  · set θ := (l' - l) / (q - l) with hθ
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
    have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one (by linarith)]; linarith
    have hl : l' = θ * q + (1 - θ) * l := by rw [hθ]; field_simp; ring
    have hconv := (dq_convex q hq0 hq1).2 (⟨hq0.le, hq1.le⟩ : q ∈ Set.Icc (0 : ℝ) 1)
      (⟨hl0, by linarith⟩ : l ∈ Set.Icc (0 : ℝ) 1) hθ0 (by linarith : (0 : ℝ) ≤ 1 - θ)
      (by ring)
    simp only [smul_eq_mul] at hconv
    rw [← hl, dq_self q hq0 hq1] at hconv
    have := dq_nonneg q l hq0 hq1 hl0 (by linarith)
    nlinarith

section
variable (p : ℝ)

/-- `g(l) = D(l‖p) − H̄(l)`. -/
noncomputable def g (l : ℝ) : ℝ := dq p l - Hbar l

/-- The minimizer `λ* = √p/(√p + √(1−p))`. -/
noncomputable def ls : ℝ := Real.sqrt p / (Real.sqrt p + Real.sqrt (1 - p))

/-- `s = √p + √(1−p)`. -/
noncomputable def sp : ℝ := Real.sqrt p + Real.sqrt (1 - p)

end

lemma sp_pos {p : ℝ} (hp0 : 0 < p) : 0 < sp p := by
  unfold sp; have := Real.sqrt_pos.mpr hp0; positivity

lemma ls_props {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    0 < ls p ∧ ls p ≤ 1 / 2 ∧ 1 - ls p = Real.sqrt (1 - p) / sp p := by
  have h1 := Real.sqrt_pos.mpr hp0
  have h2 : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.mpr (by linarith)
  have hs := sp_pos hp0
  refine ⟨div_pos h1 hs, ?_, ?_⟩
  · unfold ls
    rw [div_le_iff₀ (by positivity)]
    have : Real.sqrt p ≤ Real.sqrt (1 - p) := Real.sqrt_le_sqrt (by linarith)
    linarith
  · have hs' : 0 < Real.sqrt p + Real.sqrt (1 - p) := by positivity
    unfold ls sp
    field_simp
    ring

lemma g_low {p l : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hl0 : 0 ≤ l) (hl1 : l ≤ 1 / 2) :
    g p l = 2 * dq (ls p) l - 2 * logb 2 (sp p) := by
  obtain ⟨hls0, hls1, hls2⟩ := ls_props hp0 hp1
  have hs := sp_pos hp0
  have h1 := Real.sqrt_pos.mpr hp0
  have h2 : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.mpr (by linarith)
  unfold g Hbar H2
  rw [min_eq_left hl1, dq_eq p l hp0 (by linarith), dq_eq (ls p) l hls0 (by linarith)]
  unfold logb Real.binEntropy
  rw [Real.log_inv, Real.log_inv]
  have hlogp : log p = 2 * log (ls p) + 2 * log (sp p) := by
    have : ls p * sp p = Real.sqrt p := by
      have hs' : 0 < Real.sqrt p + Real.sqrt (1 - p) := by positivity
      unfold ls sp; field_simp
    rw [← mul_add, ← Real.log_mul hls0.ne' hs.ne', this, Real.log_sqrt hp0.le]
    ring
  have hlogq : log (1 - p) = 2 * log (1 - ls p) + 2 * log (sp p) := by
    have : (1 - ls p) * sp p = Real.sqrt (1 - p) := by rw [hls2]; field_simp
    rw [← mul_add, ← Real.log_mul (by linarith) hs.ne', this, Real.log_sqrt (by linarith)]
    ring
  rw [hlogp, hlogq]
  field_simp
  ring

lemma g_high {p l : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hl : 1 / 2 ≤ l) :
    g p l = dq p l - 1 := by
  unfold g Hbar H2
  rw [min_eq_right hl]
  have : Real.binEntropy (1 / 2) = Real.log 2 := by
    rw [one_div]; exact Real.binEntropy_two_inv
  rw [this, div_self (Real.log_pos (by norm_num)).ne']

lemma g_ls {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    g p (ls p) = -Real.logb 2 (1 + 2 * Real.sqrt (p * (1 - p))) := by
  obtain ⟨hls0, hls1, hls2⟩ := ls_props hp0 hp1
  rw [g_low hp0 hp1 hls0.le hls1, dq_self _ hls0 (by linarith), mul_zero, zero_sub]
  have hs := sp_pos hp0
  have e : sp p ^ 2 = 1 + 2 * Real.sqrt (p * (1 - p)) := by
    unfold sp
    rw [add_sq, Real.sq_sqrt hp0.le, Real.sq_sqrt (by linarith), Real.sqrt_mul hp0.le]
    ring
  rw [← e, Real.logb_pow]
  push_cast
  ring

/-- `g` is nonincreasing on `[0, λ*]`. -/
lemma g_dec {p l l' : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hl0 : 0 ≤ l) (hll : l ≤ l')
    (hl' : l' ≤ ls p) : g p l' ≤ g p l := by
  obtain ⟨hls0, hls1, hls2⟩ := ls_props hp0 hp1
  rw [g_low hp0 hp1 hl0 (by linarith), g_low hp0 hp1 (by linarith) (by linarith)]
  have := dq_mono_left (ls p) l l' hls0 (by linarith) hl0 hll hl'
  linarith

/-- `g` is nondecreasing on `[λ*, 1]`. -/
lemma g_inc {p l l' : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hl : ls p ≤ l) (hll : l ≤ l')
    (hl' : l' ≤ 1) : g p l ≤ g p l' := by
  obtain ⟨hls0, hls1, hls2⟩ := ls_props hp0 hp1
  have lowpart : ∀ a b : ℝ, ls p ≤ a → a ≤ b → b ≤ 1 / 2 → g p a ≤ g p b := by
    intro a b ha hab hb
    rw [g_low hp0 hp1 (by linarith) (by linarith), g_low hp0 hp1 (by linarith) hb]
    have := dq_mono_right (ls p) a b hls0 (by linarith) ha hab (by linarith)
    linarith
  have highpart : ∀ a b : ℝ, 1 / 2 ≤ a → a ≤ b → b ≤ 1 → g p a ≤ g p b := by
    intro a b ha hab hb
    rw [g_high hp0 hp1 ha, g_high hp0 hp1 (by linarith)]
    have := dq_mono_right p a b hp0 (by linarith) (by linarith) hab hb
    linarith
  by_cases h1 : l' ≤ 1 / 2
  · exact lowpart l l' hl hll h1
  · by_cases h2 : 1 / 2 ≤ l
    · exact highpart l l' h2 hll hl'
    · push_neg at h1 h2
      exact (lowpart l (1 / 2) hl h2.le le_rfl).trans (highpart (1 / 2) l' le_rfl h1.le hl')

lemma cond_iff {p l : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    p ≤ l ^ 2 / (l ^ 2 + (1 - l) ^ 2) ↔ ls p ≤ l := by
  have hs := sp_pos hp0
  have h1 := Real.sqrt_pos.mpr hp0
  have h2 : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.mpr (by linarith)
  have hden : 0 < l ^ 2 + (1 - l) ^ 2 := by nlinarith
  rw [le_div_iff₀ hden]
  unfold ls
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < Real.sqrt p + Real.sqrt (1 - p))]
  -- `√p (1-l) ≤ l √(1-p)` iff squares
  have key : Real.sqrt p * (1 - l) ≤ l * Real.sqrt (1 - p) ↔
      p * (1 - l) ^ 2 ≤ l ^ 2 * (1 - p) := by
    have ha : 0 ≤ Real.sqrt p * (1 - l) := mul_nonneg h1.le (by linarith)
    have hb : 0 ≤ l * Real.sqrt (1 - p) := mul_nonneg hl0 h2.le
    rw [← pow_le_pow_iff_left₀ ha hb two_ne_zero, mul_pow, mul_pow, Real.sq_sqrt hp0.le,
      Real.sq_sqrt (by linarith)]
  constructor
  · intro h
    have : p * (1 - l) ^ 2 ≤ l ^ 2 * (1 - p) := by nlinarith
    have := key.mpr this
    nlinarith
  · intro h
    have : Real.sqrt p * (1 - l) ≤ l * Real.sqrt (1 - p) := by nlinarith
    have := key.mp this
    nlinarith

lemma cond_iff2 {p l : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    l ^ 2 / (l ^ 2 + (1 - l) ^ 2) ≤ p ↔ l ≤ ls p := by
  have h1 := Real.sqrt_pos.mpr hp0
  have h2 : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.mpr (by linarith)
  have hden : 0 < l ^ 2 + (1 - l) ^ 2 := by nlinarith
  rw [div_le_iff₀ hden]
  unfold ls
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < Real.sqrt p + Real.sqrt (1 - p))]
  have key : l * Real.sqrt (1 - p) ≤ Real.sqrt p * (1 - l) ↔
      l ^ 2 * (1 - p) ≤ p * (1 - l) ^ 2 := by
    have ha : 0 ≤ Real.sqrt p * (1 - l) := mul_nonneg h1.le (by linarith)
    have hb : 0 ≤ l * Real.sqrt (1 - p) := mul_nonneg hl0 h2.le
    rw [← pow_le_pow_iff_left₀ hb ha two_ne_zero, mul_pow, mul_pow, Real.sq_sqrt hp0.le,
      Real.sq_sqrt (by linarith)]
  constructor
  · intro h
    have : l ^ 2 * (1 - p) ≤ p * (1 - l) ^ 2 := by nlinarith
    have := key.mpr this
    nlinarith
  · intro h
    have : l * Real.sqrt (1 - p) ≤ Real.sqrt p * (1 - l) := by nlinarith
    have := key.mp this
    nlinarith

end L22

namespace L23

open Real L22

/-- The minimizer `λ_min(p)` of Lemma 22. -/
noncomputable def lmin (l₁ l₂ p : ℝ) : ℝ := min (max (ls p) l₁) l₂

/-- The minimum `E(p)` as a real number. -/
noncomputable def Er (l₁ l₂ p : ℝ) : ℝ := g p (lmin l₁ l₂ p)

lemma lmin_mem {l₁ l₂ p : ℝ} (h12 : l₁ ≤ l₂) : lmin l₁ l₂ p ∈ Set.Icc l₁ l₂ :=
  ⟨le_min (le_max_right _ _) h12, min_le_right _ _⟩

lemma lmin_min {l₁ l₂ p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (h0 : 0 ≤ l₁) (h12 : l₁ ≤ l₂)
    (h1 : l₂ ≤ 1) : ∀ l ∈ Set.Icc l₁ l₂, g p (lmin l₁ l₂ p) ≤ g p l := by
  intro l hl
  have hlmin : lmin l₁ l₂ p = min (max (ls p) l₁) l₂ := rfl
  by_cases hA : ls p ≤ l₁
  · have : lmin l₁ l₂ p = l₁ := by rw [hlmin, max_eq_right hA, min_eq_left h12]
    rw [this]; exact g_inc hp0 hp1 hA hl.1 (hl.2.trans h1)
  · push_neg at hA
    by_cases hB : l₂ ≤ ls p
    · have : lmin l₁ l₂ p = l₂ := by rw [hlmin, max_eq_left hA.le, min_eq_right hB]
      rw [this]; exact g_dec hp0 hp1 (h0.trans hl.1) hl.2 hB
    · push_neg at hB
      have : lmin l₁ l₂ p = ls p := by rw [hlmin, max_eq_left hA.le, min_eq_left hB.le]
      rw [this]
      by_cases hl' : l ≤ ls p
      · exact g_dec hp0 hp1 (h0.trans hl.1) hl' le_rfl
      · push_neg at hl'
        exact g_inc hp0 hp1 le_rfl hl'.le (hl.2.trans h1)

lemma G_eq {l p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    klB l p - ((Hbar l : ℝ) : EReal) = ((g p l : ℝ) : EReal) := by
  rw [klB_eq l p hp0 hp1]
  unfold g
  rw [EReal.coe_sub]

lemma E_eq {l₁ l₂ p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (h0 : 0 ≤ l₁) (h12 : l₁ ≤ l₂)
    (h1 : l₂ ≤ 1) :
    (⨅ l ∈ Set.Icc l₁ l₂, (klB l p - ((Hbar l : ℝ) : EReal))) = ((Er l₁ l₂ p : ℝ) : EReal) := by
  have hp1' : p < 1 := by linarith
  apply le_antisymm
  · have := iInf₂_le (f := fun l (_ : l ∈ Set.Icc l₁ l₂) => klB l p - ((Hbar l : ℝ) : EReal))
      (lmin l₁ l₂ p) (lmin_mem h12)
    rw [G_eq hp0 hp1'] at this
    exact this
  · apply le_iInf₂
    intro l hl
    rw [G_eq hp0 hp1']
    exact EReal.coe_le_coe_iff.mpr (lmin_min hp0 hp1 h0 h12 h1 l hl)

/-- The upper bound `E(p) ≤ g_p(l)` for every `l` of the interval. -/
lemma Er_le {l₁ l₂ p l : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (h0 : 0 ≤ l₁) (h12 : l₁ ≤ l₂)
    (h1 : l₂ ≤ 1) (hl : l ∈ Set.Icc l₁ l₂) : Er l₁ l₂ p ≤ g p l :=
  lmin_min hp0 hp1 h0 h12 h1 l hl

/-- Strict decrease of `D(a‖·)` on `(0, a] ∩ (0,1)` (from Lemma 7). -/
lemma dq_strictAnti {a b b' : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hbb : b < b')
    (hb' : b' ≤ a) (hb1 : b' < 1) : dq b' a < dq b a := by
  have h7 := (lemma_7 a ha0 ha1).1.2
  have := h7 ⟨hb0, by linarith⟩ ⟨by linarith, hb'⟩ hbb
  simp only at this
  rw [klB_eq a b hb0 (by linarith), klB_eq a b' (by linarith) hb1] at this
  exact EReal.coe_lt_coe_iff.mp this

lemma H2_strictMono {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1 / 2) : H2 x < H2 y := by
  unfold H2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply div_lt_div_of_pos_right _ hl2
  exact Real.binEntropy_strictMonoOn ⟨hx, by linarith⟩ ⟨by linarith, by linarith⟩ hxy

lemma Er_strictAnti {l₁ l₂ : ℝ} (h0 : 0 < l₁) (h12 : l₁ < l₂) (h1 : l₂ ≤ 1) :
    StrictAntiOn (Er l₁ l₂) (Set.Ioc 0 (min l₂ (1 / 2))) := by
  intro p hp p' hp' hpp'
  have hp'2 : p' ≤ 1 / 2 := hp'.2.trans (min_le_right _ _)
  have hp'l2 : p' ≤ l₂ := hp'.2.trans (min_le_left _ _)
  have hp2 : p ≤ 1 / 2 := by linarith
  set l := lmin l₁ l₂ p with hl
  have hlmem : l ∈ Set.Icc l₁ l₂ := lmin_mem h12.le
  have hEp : Er l₁ l₂ p = g p l := rfl
  by_cases hcase : p' ≤ l
  · have h1' := Er_le hp'.1 hp'2 h0.le h12.le h1 hlmem
    have h2' : g p' l < g p l := by
      unfold g
      have := dq_strictAnti (a := l) (by linarith [hlmem.1]) (hlmem.2.trans h1) hp.1 hpp' hcase
        (by linarith)
      linarith
    rw [hEp]; linarith
  · push_neg at hcase
    have hp'mem : p' ∈ Set.Icc l₁ l₂ := ⟨by linarith [hlmem.1], hp'l2⟩
    have h1' := Er_le hp'.1 hp'2 h0.le h12.le h1 hp'mem
    have hgp' : g p' p' = -H2 p' := by
      unfold g Hbar
      rw [dq_self p' hp'.1 (by linarith), min_eq_left hp'2]; ring
    have hl2 : l ≤ 1 / 2 := by linarith
    have hgl : -H2 l ≤ g p l := by
      unfold g Hbar
      rw [min_eq_left hl2]
      have := dq_nonneg p l hp.1 (by linarith) (by linarith [hlmem.1]) (hlmem.2.trans h1)
      linarith
    have hH := H2_strictMono (by linarith [hlmem.1]) hcase hp'2
    rw [hEp]; linarith

lemma dq_lower {p l : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    l * Real.logb 2 (1 / p) - 1 ≤ dq p l := by
  rw [dq_eq p l hp0 (by linarith)]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : Real.binEntropy l ≤ Real.log 2 := Real.binEntropy_le_log_two
  have hbe : Real.binEntropy l = -(l * Real.log l) - (1 - l) * Real.log (1 - l) := by
    unfold Real.binEntropy; rw [Real.log_inv, Real.log_inv]; ring
  have hlog1 : Real.log (1 - p) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hlogb : Real.logb 2 (1 / p) = -Real.log p / Real.log 2 := by
    rw [Real.logb, one_div, Real.log_inv]
  rw [hlogb, le_div_iff₀ hl2]
  have : (1 - l) * Real.log (1 - p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hlog1
  have e : (l * (-Real.log p / Real.log 2) - 1) * Real.log 2 = -(l * Real.log p) - Real.log 2 := by
    field_simp
  rw [e]
  linarith

lemma Er_lower {l₁ l₂ p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (h0 : 0 < l₁) (h12 : l₁ ≤ l₂)
    (h1 : l₂ ≤ 1) : l₁ * Real.logb 2 (1 / p) - 2 ≤ Er l₁ l₂ p := by
  have hlmem : lmin l₁ l₂ p ∈ Set.Icc l₁ l₂ := lmin_mem h12
  unfold Er g
  have h1' := dq_lower hp0 hp1 (by linarith [hlmem.1]) (hlmem.2.trans h1)
  have hH : Hbar (lmin l₁ l₂ p) ≤ 1 := by
    unfold Hbar H2
    rw [div_le_one (Real.log_pos (by norm_num))]
    exact Real.binEntropy_le_log_two
  have hlog : 0 ≤ Real.logb 2 (1 / p) := by
    apply Real.logb_nonneg (by norm_num)
    rw [le_div_iff₀ hp0]; linarith
  have : l₁ * Real.logb 2 (1 / p) ≤ lmin l₁ l₂ p * Real.logb 2 (1 / p) :=
    mul_le_mul_of_nonneg_right hlmem.1 hlog
  linarith

lemma ls_cont : ContinuousOn ls (Set.Ioo 0 1) := by
  unfold ls
  apply ContinuousOn.div
  · exact Real.continuous_sqrt.continuousOn
  · exact (Real.continuous_sqrt.add (Real.continuous_sqrt.comp (continuous_const.sub
      continuous_id))).continuousOn
  · intro p hp
    have := Real.sqrt_pos.mpr hp.1
    have := Real.sqrt_nonneg (1 - p)
    linarith

lemma lmin_cont (l₁ l₂ : ℝ) : ContinuousOn (lmin l₁ l₂) (Set.Ioo 0 1) := by
  unfold lmin
  exact ContinuousOn.inf (ContinuousOn.sup ls_cont continuousOn_const) continuousOn_const

lemma H2_cont : Continuous H2 := by
  unfold H2
  exact Real.binEntropy_continuous.div_const _

lemma dq_formula_cont {m : ℝ → ℝ} (hm : ContinuousOn m (Set.Ioo 0 1)) :
    ContinuousOn (fun p => (m p * Real.log (m p) + (1 - m p) * Real.log (1 - m p) -
      m p * Real.log p - (1 - m p) * Real.log (1 - p)) / Real.log 2) (Set.Ioo 0 1) := by
  apply ContinuousOn.div_const
  have hml : ContinuousOn (fun p => m p * Real.log (m p)) (Set.Ioo 0 1) :=
    Real.continuous_mul_log.comp_continuousOn hm
  have hml2 : ContinuousOn (fun p => (1 - m p) * Real.log (1 - m p)) (Set.Ioo 0 1) :=
    Real.continuous_mul_log.comp_continuousOn (continuousOn_const.sub hm)
  have hlp : ContinuousOn (fun p : ℝ => Real.log p) (Set.Ioo 0 1) :=
    Real.continuousOn_log.mono (fun p hp => (ne_of_gt hp.1))
  have hlq : ContinuousOn (fun p : ℝ => Real.log (1 - p)) (Set.Ioo 0 1) := by
    apply ContinuousOn.log (continuousOn_const.sub continuousOn_id)
    intro p hp; have := hp.2; simp; linarith
  exact ((hml.add hml2).sub (hm.mul hlp)).sub ((continuousOn_const.sub hm).mul hlq)

lemma Er_cont {l₁ l₂ : ℝ} : ContinuousOn (Er l₁ l₂) (Set.Ioo 0 1) := by
  have h1 := dq_formula_cont (lmin_cont l₁ l₂)
  have h2 : ContinuousOn (fun p => Hbar (lmin l₁ l₂ p)) (Set.Ioo 0 1) := by
    unfold Hbar
    exact H2_cont.comp_continuousOn (ContinuousOn.inf (lmin_cont l₁ l₂) continuousOn_const)
  apply (h1.sub h2).congr
  intro p hp
  simp only [Er, g]
  rw [dq_eq p _ hp.1 hp.2]
  rfl

lemma Dr_cont (a : ℝ) : ContinuousOn (fun p => dq p a) (Set.Ioo 0 1) := by
  have h1 := dq_formula_cont (m := fun _ => a) continuousOn_const
  apply h1.congr
  intro p hp
  simp only
  rw [dq_eq p a hp.1 hp.2]

lemma ereal_min_coe (x y : ℝ) : min (x : EReal) (y : EReal) = ((min x y : ℝ) : EReal) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (EReal.coe_le_coe_iff.mpr h)]
  · rw [min_eq_right h, min_eq_right (EReal.coe_le_coe_iff.mpr h)]

lemma logb_inv_gt {K p : ℝ} (hp0 : 0 < p) (hp : p < (2 : ℝ) ^ (-K)) : K < Real.logb 2 (1 / p) := by
  have h := Real.logb_lt_logb one_lt_two hp0 hp
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at h
  rw [one_div, Real.logb_inv]
  linarith

end L23

/-- **Lemma 23** (Monotonicity of the minimum in `p`; arXiv:2609.31596v1, Lemma 23, p. 62). Let
`0 < λ₁ < λ₂ ≤ 1` and `E(p) = min_{λ∈[λ₁,λ₂]} (D(λ‖p) − H̄(λ))` (C63).
(i) On `0 < p ≤ min{λ₂, 1/2}`, `E` is continuous and strictly decreasing, and `E(p) → ∞` as `p → 0+`.
(ii) Let `c ≥ 0` and `t > 0`. If `λ₂ ≤ 1/2`, or if `λ₂ = 1`, `λ₁ ≤ 1/2` and `t > c − 1`, then there
is a unique `p* ∈ (0, min{λ₂, 1/2})` with `min{c + E(p*), D(λ₂‖p*)} = t`.
(iii) For this `p*`, `p ∈ (0, min{λ₂, 1/2}]` satisfies `min{c + E(p), D(λ₂‖p)} > t` iff `p < p*`. -/
theorem solution (l₁ l₂ : ℝ) (h0 : 0 < l₁) (h12 : l₁ < l₂) (h1 : l₂ ≤ 1) :
    let E : ℝ → EReal := fun p => ⨅ l ∈ Set.Icc l₁ l₂, (klB l p - ((Hbar l : ℝ) : EReal))
    (ContinuousOn E (Set.Ioc 0 (min l₂ (1 / 2))) ∧ StrictAntiOn E (Set.Ioc 0 (min l₂ (1 / 2))) ∧
      Tendsto E (𝓝[>] 0) (𝓝 ⊤)) ∧
    (∀ c t : ℝ, 0 ≤ c → 0 < t → (l₂ ≤ 1 / 2 ∨ (l₂ = 1 ∧ l₁ ≤ 1 / 2 ∧ c - 1 < t)) →
      ∃! ps : ℝ, ps ∈ Set.Ioo 0 (min l₂ (1 / 2)) ∧ min ((c : EReal) + E ps) (klB l₂ ps) = t) ∧
    (∀ c t : ℝ, 0 ≤ c → 0 < t → (l₂ ≤ 1 / 2 ∨ (l₂ = 1 ∧ l₁ ≤ 1 / 2 ∧ c - 1 < t)) →
      ∀ ps ∈ Set.Ioo 0 (min l₂ (1 / 2)), min ((c : EReal) + E ps) (klB l₂ ps) = t →
        ∀ p ∈ Set.Ioc 0 (min l₂ (1 / 2)),
          ((t : EReal) < min ((c : EReal) + E p) (klB l₂ p) ↔ p < ps)) := by
  intro E
  set pb := min l₂ (1 / 2) with hpb
  have hpb2 : pb ≤ 1 / 2 := min_le_right _ _
  have hpbl2 : pb ≤ l₂ := min_le_left _ _
  have hpb0 : 0 < pb := lt_min (by linarith) (by norm_num)
  have hEeq : ∀ p ∈ Set.Ioc 0 pb, E p = ((L23.Er l₁ l₂ p : ℝ) : EReal) := fun p hp =>
    L23.E_eq hp.1 (hp.2.trans hpb2) h0.le h12.le h1
  have hEc : ContinuousOn (L23.Er l₁ l₂) (Set.Ioc 0 pb) :=
    L23.Er_cont.mono (fun p hp => ⟨hp.1, by linarith [hp.2, hpb2]⟩)
  have hEa : StrictAntiOn (L23.Er l₁ l₂) (Set.Ioc 0 pb) := L23.Er_strictAnti h0 h12 h1
  -- `Φ(p) = min(c + E(p), D(λ₂‖p))` as a real function
  have hDc : ContinuousOn (fun p => L22.dq p l₂) (Set.Ioc 0 pb) :=
    (L23.Dr_cont l₂).mono (fun p hp => ⟨hp.1, by linarith [hp.2, hpb2]⟩)
  have hDa : StrictAntiOn (fun p => L22.dq p l₂) (Set.Ioc 0 pb) := by
    intro p hp p' hp' h
    exact L23.dq_strictAnti (by linarith) h1 hp.1 h (hp'.2.trans hpbl2) (by linarith [hp'.2])
  have hΦeq : ∀ c : ℝ, ∀ p ∈ Set.Ioc 0 pb, min ((c : EReal) + E p) (klB l₂ p) =
      ((min (c + L23.Er l₁ l₂ p) (L22.dq p l₂) : ℝ) : EReal) := by
    intro c p hp
    rw [hEeq p hp, L22.klB_eq l₂ p hp.1 (by linarith [hp.2]), ← EReal.coe_add, L23.ereal_min_coe]
  have hΦc : ∀ c : ℝ, ContinuousOn (fun p => min (c + L23.Er l₁ l₂ p) (L22.dq p l₂))
      (Set.Ioc 0 pb) := fun c => ContinuousOn.inf (continuousOn_const.add hEc) hDc
  have hΦa : ∀ c : ℝ, StrictAntiOn (fun p => min (c + L23.Er l₁ l₂ p) (L22.dq p l₂))
      (Set.Ioc 0 pb) := by
    intro c p hp p' hp' h
    have e1 := hEa hp hp' h
    have e2 := hDa hp hp' h
    simp only at e1 e2 ⊢
    exact lt_min (lt_of_le_of_lt (min_le_left _ _) (by linarith))
      (lt_of_le_of_lt (min_le_right _ _) e2)
  -- small `p` make `Φ` large
  have hsmall : ∀ c t : ℝ, 0 ≤ c → ∃ p₀ ∈ Set.Ioc 0 pb,
      t < min (c + L23.Er l₁ l₂ p₀) (L22.dq p₀ l₂) := by
    intro c t hc
    set K : ℝ := (|t| + 3) / l₁ with hK
    set p₀ := min (pb / 2) ((2 : ℝ) ^ (-K) / 2) with hp₀
    have hp₀0 : 0 < p₀ := lt_min (by linarith) (by positivity)
    have hp₀pb : p₀ ≤ pb := (min_le_left _ _).trans (by linarith)
    have hp₀K : p₀ < (2 : ℝ) ^ (-K) := lt_of_le_of_lt (min_le_right _ _)
      (by have : (0 : ℝ) < 2 ^ (-K) := by positivity
          linarith)
    have hlog := L23.logb_inv_gt hp₀0 hp₀K
    have hE := L23.Er_lower hp₀0 (hp₀pb.trans hpb2) h0 h12.le h1
    have hD := L23.dq_lower hp₀0 (hp₀pb.trans hpb2) (by linarith) h1
    have hl1K : l₁ * K = |t| + 3 := by rw [hK]; field_simp
    have ht : t ≤ |t| := le_abs_self t
    have ht0 : 0 ≤ |t| := abs_nonneg t
    refine ⟨p₀, ⟨hp₀0, hp₀pb⟩, lt_min ?_ ?_⟩
    · have : l₁ * K < l₁ * Real.logb 2 (1 / p₀) := mul_lt_mul_of_pos_left hlog h0
      linarith
    · have hKpos : 0 < K := by rw [hK]; positivity
      have : l₁ * Real.logb 2 (1 / p₀) < l₂ * Real.logb 2 (1 / p₀) :=
        mul_lt_mul_of_pos_right h12 (by linarith)
      have : l₁ * K < l₁ * Real.logb 2 (1 / p₀) := mul_lt_mul_of_pos_left hlog h0
      linarith
  -- the right end of the range is below `t`
  have hend : ∀ c t : ℝ, 0 ≤ c → 0 < t → (l₂ ≤ 1 / 2 ∨ (l₂ = 1 ∧ l₁ ≤ 1 / 2 ∧ c - 1 < t)) →
      min (c + L23.Er l₁ l₂ pb) (L22.dq pb l₂) < t := by
    intro c t hc ht hcase
    rcases hcase with hA | ⟨hB1, hB2, hB3⟩
    · have : pb = l₂ := min_eq_left hA
      have hd : L22.dq pb l₂ = 0 := by rw [this]; exact L22.dq_self l₂ (by linarith) (by linarith)
      exact lt_of_le_of_lt (min_le_right _ _) (by rw [hd]; exact ht)
    · have : pb = 1 / 2 := by rw [hpb, hB1]; norm_num
      have hmem : pb ∈ Set.Icc l₁ l₂ := ⟨by rw [this]; exact hB2, by rw [this, hB1]; norm_num⟩
      have hle := L23.Er_le (p := pb) hpb0 hpb2 h0.le h12.le h1 hmem
      have hg : L22.g pb pb = -1 := by
        unfold L22.g Hbar
        rw [L22.dq_self pb hpb0 (by linarith), this, min_self]
        unfold H2
        rw [one_div, Real.binEntropy_two_inv, div_self (Real.log_pos (by norm_num)).ne']
        ring
      have : L23.Er l₁ l₂ pb ≤ -1 := by
        rw [hg] at hle; exact hle
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (continuous_coe_real_ereal.comp_continuousOn hEc).congr hEeq
  · intro p hp p' hp' h
    rw [hEeq p hp, hEeq p' hp']
    exact EReal.coe_lt_coe_iff.mpr (hEa hp hp' h)
  · rw [EReal.tendsto_nhds_top_iff_real]
    intro x
    set K : ℝ := (|x| + 3) / l₁ with hK
    set δ := min pb ((2 : ℝ) ^ (-K)) with hδ
    have hδ0 : 0 < δ := lt_min hpb0 (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hδ0] with p hp
    have hp0 := hp.1
    have hppb : p ≤ pb := le_of_lt (lt_of_lt_of_le hp.2 (min_le_left _ _))
    have hpK : p < (2 : ℝ) ^ (-K) := lt_of_lt_of_le hp.2 (min_le_right _ _)
    rw [hEeq p ⟨hp0, hppb⟩, EReal.coe_lt_coe_iff]
    have hlog := L23.logb_inv_gt hp0 hpK
    have hE := L23.Er_lower hp0 (hppb.trans hpb2) h0 h12.le h1
    have hl1K : l₁ * K = |x| + 3 := by rw [hK]; field_simp
    have : l₁ * K < l₁ * Real.logb 2 (1 / p) := mul_lt_mul_of_pos_left hlog h0
    have := le_abs_self x
    linarith
  · intro c t hc ht hcase
    obtain ⟨p₀, hp₀, hp₀t⟩ := hsmall c t hc
    have hpbt := hend c t hc ht hcase
    have hIVT := intermediate_value_Icc' hp₀.2 ((hΦc c).mono (fun p hp =>
      ⟨lt_of_lt_of_le hp₀.1 hp.1, hp.2⟩))
    obtain ⟨ps, hps, hpsv⟩ := hIVT ⟨hpbt.le, hp₀t.le⟩
    have hps0 : 0 < ps := lt_of_lt_of_le hp₀.1 hps.1
    have hpsne : ps ≠ pb := by
      intro h; rw [h] at hpsv; simp only at hpsv; linarith
    have hpslt : ps < pb := lt_of_le_of_ne hps.2 hpsne
    refine ⟨ps, ⟨⟨hps0, hpslt⟩, ?_⟩, ?_⟩
    · rw [hΦeq c ps ⟨hps0, hps.2⟩]
      simp only at hpsv
      rw [hpsv]
    · rintro q ⟨hq, hqeq⟩
      rw [hΦeq c q ⟨hq.1, hq.2.le⟩, EReal.coe_eq_coe_iff] at hqeq
      simp only at hpsv
      exact (hΦa c).injOn ⟨hq.1, hq.2.le⟩ ⟨hps0, hps.2⟩ (hqeq.trans hpsv.symm)
  · intro c t hc ht hcase ps hps hpseq p hp
    rw [hΦeq c ps ⟨hps.1, hps.2.le⟩, EReal.coe_eq_coe_iff] at hpseq
    rw [hΦeq c p hp, EReal.coe_lt_coe_iff]
    constructor
    · intro h
      by_contra hcon
      push_neg at hcon
      have := (hΦa c).antitoneOn ⟨hps.1, hps.2.le⟩ hp hcon
      linarith
    · intro h
      have := hΦa c hp ⟨hps.1, hps.2.le⟩ h
      linarith

