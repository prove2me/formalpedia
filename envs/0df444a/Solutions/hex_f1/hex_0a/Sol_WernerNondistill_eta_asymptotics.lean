-- Prove2me | solution 1 for WernerNondistill.eta_asymptotics
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:34:23.752384+00:00
-- url     : https://prove2.me/submissions/f9e440fd-ec14-4637-ab1c-1700b00dc0e6

import Mathlib
import Definitions.hex_bf.hex_6b.Def_WernerNondistill_Gamma

/-!
Bharti, Gajjala, Haug, arXiv:2607.24479v1, End of the proof of Corollary 9.4, p. 18 (`c0 = arsinh(1/2)`): "The same calculation applied to
`r_k(c/k) = 1 − 2S_k(c)` shows that the earlier constants also satisfy `k η_k → c0`; the gain in
Equation (87) is a finite-k sharpening."
-/

open Matrix
open Filter Topology

open WernerNondistill

/-- `r_k` is continuous. -/
private lemma rPoly_continuous' (k : ℕ) : Continuous (rPoly k) := by
  unfold rPoly; fun_prop

/-- `r_k` is strictly decreasing on `[0, 1]` for `k ≥ 1`. -/
private lemma rPoly_strictAntiOn' (k : ℕ) (hk : 1 ≤ k) :
    StrictAntiOn (rPoly k) (Set.Icc 0 1) := by
  intro a ha b hb hab
  simp only [Set.mem_Icc] at ha hb
  unfold rPoly
  have hk0 : k ≠ 0 := by omega
  have h1 : (1 + a) ^ k < (1 + b) ^ k := pow_lt_pow_left₀ (by linarith) (by linarith) hk0
  have h2 : (1 - b) ^ k ≤ (1 - a) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
  linarith

private lemma rPoly_zero' (k : ℕ) : rPoly k 0 = 1 := by simp [rPoly]

private lemma rPoly_one_neg' (k : ℕ) (hk : 1 ≤ k) : rPoly k 1 < 0 := by
  unfold rPoly
  have h2 : (2:ℝ) ≤ 2 ^ k := by
    calc (2:ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have h0 : ((1:ℝ) - 1) ^ k = 0 := by
    rw [sub_self]; exact zero_pow (by omega)
  rw [h0]
  norm_num
  linarith

/-- `η_k` is the unique zero of `r_k` in `(0, 1)`. -/
private lemma eta_spec' (k : ℕ) (hk : 1 ≤ k) :
    ∃ e, e ∈ Set.Ioo (0:ℝ) 1 ∧ rPoly k e = 0 ∧ eta k = e := by
  have hc : ContinuousOn (rPoly k) (Set.Icc 0 1) := (rPoly_continuous' k).continuousOn
  have h0 := rPoly_zero' k
  have h1 := rPoly_one_neg' k hk
  obtain ⟨e, he, hre⟩ : ∃ e ∈ Set.Icc (0:ℝ) 1, rPoly k e = 0 := by
    have := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num) hc
    exact this ⟨le_of_lt h1, by rw [h0]; norm_num⟩
  have he0 : 0 < e := by
    rcases he.1.lt_or_eq with h | h
    · exact h
    · subst h; rw [h0] at hre; norm_num at hre
  have he1 : e < 1 := by
    rcases he.2.lt_or_eq with h | h
    · exact h
    · subst h; linarith
  have hS : {a : ℝ | a ∈ Set.Ioc 0 1 ∧ rPoly k a = 0} = {e} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ha, hra⟩
      exact (rPoly_strictAntiOn' k hk).injOn ⟨ha.1.le, ha.2⟩ he (hra.trans hre.symm)
    · rintro rfl
      exact ⟨⟨he0, he.2⟩, hre⟩
  refine ⟨e, ⟨he0, he1⟩, hre, ?_⟩
  unfold eta
  rw [hS, csSup_singleton]

private lemma lt_eta' (k : ℕ) (hk : 1 ≤ k) (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hr : 0 < rPoly k b) : b < eta k := by
  obtain ⟨e, he, hre, hee⟩ := eta_spec' k hk
  rw [hee]
  exact ((rPoly_strictAntiOn' k hk).lt_iff_gt ⟨he.1.le, he.2.le⟩ ⟨hb0, hb1⟩).1
    (by rw [hre]; exact hr)

private lemma eta_lt' (k : ℕ) (hk : 1 ≤ k) (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hr : rPoly k b < 0) : eta k < b := by
  obtain ⟨e, he, hre, hee⟩ := eta_spec' k hk
  rw [hee]
  exact ((rPoly_strictAntiOn' k hk).lt_iff_gt ⟨hb0, hb1⟩ ⟨he.1.le, he.2.le⟩).1
    (by rw [hre]; exact hr)

/-- `r_k(s/k) → 1 + e^{-s} − e^{s}`. -/
private lemma tendsto_rPoly' (s : ℝ) :
    Tendsto (fun k : ℕ => rPoly k (s / k)) atTop (𝓝 (1 + Real.exp (-s) - Real.exp s)) := by
  have h1 := Real.tendsto_one_add_div_pow_exp s
  have h2 := Real.tendsto_one_add_div_pow_exp (-s)
  have : (fun k : ℕ => rPoly k (s / k)) =
      fun k : ℕ => 1 + (1 + (-s) / k) ^ k - (1 + s / k) ^ k := by
    funext k; unfold rPoly; rw [neg_div, ← sub_eq_add_neg]
  rw [this]
  exact (tendsto_const_nhds.add h2).sub h1

private lemma f_eq' (s : ℝ) : 1 + Real.exp (-s) - Real.exp s = 1 - 2 * Real.sinh s := by
  rw [Real.sinh_eq]; ring

/-- **`k η_k → arsinh(1/2)`** (end of the proof of Corollary 9.4). -/
theorem solution :
    Tendsto (fun k : ℕ => (k : ℝ) * eta k) atTop (𝓝 (Real.arsinh (1 / 2))) := by
  set t0 := Real.arsinh (1 / 2) with ht0
  have ht0pos : 0 < t0 := Real.arsinh_pos_iff.2 (by norm_num)
  have hsinh : Real.sinh t0 = 1 / 2 := Real.sinh_arsinh _
  rw [tendsto_order]
  constructor
  · intro a ha
    set s := (max a 0 + t0) / 2 with hs
    have hm0 : 0 ≤ max a 0 := le_max_right _ _
    have ham : a ≤ max a 0 := le_max_left _ _
    have hmt : max a 0 < t0 := max_lt ha ht0pos
    have hs0 : 0 < s := by linarith
    have hst : s < t0 := by linarith
    have has : a < s := by linarith
    have hfs : 0 < 1 + Real.exp (-s) - Real.exp s := by
      rw [f_eq']
      have := Real.sinh_strictMono hst
      linarith
    have hev := (tendsto_rPoly' s).eventually (lt_mem_nhds hfs)
    have hk := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop s
    filter_upwards [hev, hk, eventually_ge_atTop 1] with k hk1 hk2 hk3
    have hkpos : (0:ℝ) < k := by exact_mod_cast hk3
    have hb := lt_eta' k hk3 (s / k) (div_nonneg hs0.le hkpos.le)
      (div_le_one_of_le₀ hk2 hkpos.le) hk1
    rw [div_lt_iff₀ hkpos] at hb
    linarith
  · intro b hb
    set s := (t0 + b) / 2 with hs
    have hs0 : 0 < s := by linarith
    have hst : t0 < s := by linarith
    have hsb : s < b := by linarith
    have hfs : 1 + Real.exp (-s) - Real.exp s < 0 := by
      rw [f_eq']
      have := Real.sinh_strictMono hst
      linarith
    have hev := (tendsto_rPoly' s).eventually (gt_mem_nhds hfs)
    have hk := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop s
    filter_upwards [hev, hk, eventually_ge_atTop 1] with k hk1 hk2 hk3
    have hkpos : (0:ℝ) < k := by exact_mod_cast hk3
    have hb' := eta_lt' k hk3 (s / k) (div_nonneg hs0.le hkpos.le)
      (div_le_one_of_le₀ hk2 hkpos.le) hk1
    rw [lt_div_iff₀ hkpos] at hb'
    linarith
