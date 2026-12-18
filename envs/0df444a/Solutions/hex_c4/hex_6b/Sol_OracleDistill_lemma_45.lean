-- Prove2me | solution 1 for OracleDistill.lemma_45
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:18:41.323252+00:00
-- url     : https://prove2.me/submissions/6d3acd9d-3422-47dc-9158-1220ea90e025

import Mathlib
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy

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

namespace L45

open L22

lemma H2_le_one (x : ℝ) : H2 x ≤ 1 := by
  unfold H2
  rw [div_le_one (Real.log_pos (by norm_num))]
  exact Real.binEntropy_le_log_two

lemma H2_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) : H2 x ≤ H2 y := by
  unfold H2
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
  exact Real.binEntropy_strictMonoOn.monotoneOn ⟨hx, by linarith⟩ ⟨by linarith, by linarith⟩ hxy

lemma H2_half : H2 (1 / 2) = 1 := by
  unfold H2
  rw [one_div, Real.binEntropy_two_inv, div_self (Real.log_pos (by norm_num)).ne']

lemma H2_cont : Continuous H2 := by
  unfold H2; exact Real.binEntropy_continuous.div_const _

lemma thr_le (α αseq h B ν : ℝ) : thr α αseq h B ν ≤ 3 / 4 := by
  unfold thr
  by_cases hne : {p : ℝ | p ∈ Set.Ioo 0 (3 / 4) ∧ BelowThr α αseq h B ν p}.Nonempty
  · exact csSup_le hne (fun p hp => hp.1.2.le)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; norm_num

lemma thr_ge (α αseq h B ν p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) (3 / 4))
    (hb : BelowThr α αseq h B ν p) : p ≤ thr α αseq h B ν :=
  le_csSup ⟨3 / 4, fun q hq => hq.1.2.le⟩ ⟨hp, hb⟩

lemma pth_le (γ ν : ℝ) : pth γ ν ≤ 3 / 4 := by
  unfold pth p3th p2th
  exact max_le (thr_le _ _ _ _ _) (thr_le _ _ _ _ _)

/-- `D(1‖q) = log₂(1/q)`. -/
lemma klB_one (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    klB 1 q = ((Real.logb 2 (1 / q) : ℝ) : EReal) := by
  unfold klB klTerm
  simp [hq0.ne']

/-- The global lower bound `D(l‖q) − H̄(l) ≥ −log₂(1 + 2√(q(1−q)))` on `[0,1]`. -/
lemma g_ge {q l : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    -Real.logb 2 (1 + 2 * Real.sqrt (q * (1 - q))) ≤ g q l := by
  rw [← g_ls hq0 hq1]
  obtain ⟨hls0, hls1, -⟩ := ls_props hq0 hq1
  by_cases h : l ≤ ls q
  · exact g_dec hq0 hq1 hl0 h le_rfl
  · push_neg at h
    exact g_inc hq0 hq1 le_rfl h.le hl1

lemma G_eq' {l p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    klB l p - ((Hbar l : ℝ) : EReal) = ((g p l : ℝ) : EReal) := by
  rw [klB_eq l p hp0 hp1]
  unfold g
  rw [EReal.coe_sub]

end L45

/-- **Lemma 45** (Distillation threshold at zero precision exponent; arXiv:2609.31596v1, Lemma 45,
p. 94). The distillation threshold (34) at `ν = 0` satisfies `p_th(γ, 0) → 3/4` as `γ → 1`. -/
theorem solution : Tendsto (fun γ => pth γ 0) (𝓝[<] 1) (𝓝 (3 / 4)) := by
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · -- lower bound: through the second branch `p^{(2)}_th`
    set p' : ℝ := (max a 0 + 3 / 4) / 2 with hp'
    have hp'a : a < p' := by have := le_max_left a 0; rw [hp']; linarith
    have hp'mem : p' ∈ Set.Ioo (0 : ℝ) (3 / 4) := by
      have := le_max_right a 0; constructor <;> rw [hp'] <;> linarith [max_lt ha (by norm_num : (0 : ℝ) < 3 / 4)]
    set q := peffOf p' with hq
    have hq0 : 0 < q := by rw [hq]; unfold peffOf; nlinarith [hp'mem.1, hp'mem.2]
    have hq1 : q < 1 / 2 := by
      rw [hq]; unfold peffOf; nlinarith [hp'mem.1, hp'mem.2, sq_nonneg (4 * p' / 3 - 1)]
    set β := Real.logb 2 (1 + 2 * Real.sqrt (q * (1 - q))) with hβ
    have hβ1 : β < 1 := by
      rw [hβ, Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)]
      norm_num
      have h4 : 4 * (q * (1 - q)) < 1 := by nlinarith [sq_nonneg (1 - 2 * q)]
      have : Real.sqrt (q * (1 - q)) < 1 / 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; nlinarith
      linarith
    -- a point `α' < 1/4` with `H(2α') > β`
    have hev : ∀ᶠ x in 𝓝 (1 / 2 : ℝ), β < H2 x :=
      (L45.H2_cont.tendsto (1 / 2)).eventually (lt_mem_nhds (by rw [L45.H2_half]; exact hβ1))
    obtain ⟨ε, hε, hεball⟩ := Metric.eventually_nhds_iff.mp hev
    set α' : ℝ := 1 / 4 - min (ε / 4) (1 / 8) with hα'
    have hmin0 : 0 < min (ε / 4) (1 / 8) := lt_min (by linarith) (by norm_num)
    have hmin1 : min (ε / 4) (1 / 8) ≤ 1 / 8 := min_le_right _ _
    have hmin2 : min (ε / 4) (1 / 8) ≤ ε / 4 := min_le_left _ _
    have hα'0 : 0 < α' := by rw [hα']; linarith
    have hα'1 : α' < 1 / 4 := by rw [hα']; linarith
    have hα'β : β < H2 (2 * α') := by
      apply hεball
      rw [Real.dist_eq, hα', abs_lt]
      constructor <;> linarith
    set γ₁ := H2 (2 * α') with hγ₁
    have hγ₁1 : γ₁ < 1 := by
      rw [hγ₁, ← L45.H2_half]
      unfold H2
      apply div_lt_div_of_pos_right _ (Real.log_pos (by norm_num))
      exact Real.binEntropy_strictMonoOn ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩
        (by linarith)
    filter_upwards [Ioo_mem_nhdsLT hγ₁1] with γ hγ
    -- `α = α^{(2)}(γ)` is at least `α'`
    set α := alpha2 γ with hα
    have hbdd : BddAbove {α : ℝ | α ∈ Set.Ioo 0 (1 / 4) ∧ H2 (2 * α) ≤ γ} :=
      ⟨1 / 4, fun x hx => hx.1.2.le⟩
    have hαα' : α' ≤ α := le_csSup hbdd ⟨⟨hα'0, hα'1⟩, hγ.1.le⟩
    have hα14 : α ≤ 1 / 4 := csSup_le ⟨α', ⟨⟨hα'0, hα'1⟩, hγ.1.le⟩⟩ (fun x hx => hx.1.2.le)
    have hHα : β < H2 (2 * α) :=
      lt_of_lt_of_le hα'β (L45.H2_mono (by linarith) (by linarith) (by linarith))
    -- `p'` lies below the threshold of the second branch
    have hbelow : BelowThr α 1 (H2 (2 * α)) (2 * H2 (2 * α)) 0 p' := by
      refine ⟨by rw [← hq]; linarith, ?_⟩
      rw [← hq]
      apply lt_min
      · -- `H(2α) < 2H(2α) + E₀`
        have hE0 : (((-β : ℝ)) : EReal) ≤ E0 q α 1 := by
          unfold E0
          apply le_iInf₂
          intro l hl
          rw [L45.G_eq' hq0 (by linarith)]
          exact EReal.coe_le_coe_iff.mpr (L45.g_ge hq0 hq1.le (by linarith [hl.1]) hl.2)
        have : ((2 * H2 (2 * α) : ℝ) : EReal) + (((-β : ℝ)) : EReal) ≤
            ((2 * H2 (2 * α) : ℝ) : EReal) + E0 q α 1 := add_le_add le_rfl hE0
        refine lt_of_lt_of_le ?_ this
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
        linarith
      · rw [L45.klB_one q hq0 (by linarith), EReal.coe_lt_coe_iff]
        have h1 : 1 < Real.logb 2 (1 / q) := by
          rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
          rw [Real.rpow_one, lt_div_iff₀ hq0]; linarith
        have := L45.H2_le_one (2 * α)
        linarith
    have hle := L45.thr_ge α 1 (H2 (2 * α)) (2 * H2 (2 * α)) 0 p' hp'mem hbelow
    calc a < p' := hp'a
      _ ≤ p2th α 1 0 := hle
      _ ≤ pth γ 0 := le_max_right _ _
  · exact Filter.Eventually.of_forall (fun γ => lt_of_le_of_lt (L45.pth_le γ 0) hb)

