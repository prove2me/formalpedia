-- Prove2me | solution 1 for MultiunitProphetEVT.gumbel_U_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:07:41.491419+00:00
-- url     : https://prove2.me/submissions/96780b97-e100-4b2c-b9f4-77fdb31b1de1

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Theorems.hex_1d.hex_0c.Thm_MultiunitProphetEVT_quantile_ERV
import Theorems.hex_87.hex_fc.Thm_MultiunitProphetEVT_U_eventually_pos

open MultiunitProphetEVT MeasureTheory ProbabilityTheory Filter Set

/-- Galois connection of the quantile at a level `p ∈ (0,1)`. -/
private lemma quantile_le_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (v : ℝ) : ResAllocGaps.quantile μ p ≤ v ↔ p ≤ cdf μ v := by
  set S := {w : ℝ | p ≤ cdf μ w} with hS
  have hbdd : BddBelow S := by
    obtain ⟨w, hw⟩ := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hp0)).exists
    refine ⟨w, fun s hs => ?_⟩
    by_contra h
    push Not at h
    have := (cdf μ).mono h.le
    simp only [hS, mem_ofPred_eq] at hs
    linarith
  have hne : S.Nonempty := by
    obtain ⟨w, hw⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hp1)).exists
    exact ⟨w, hw.le⟩
  have hq : ResAllocGaps.quantile μ p = sInf S := rfl
  constructor
  · intro hqv
    have hup : ∀ w, v < w → p ≤ cdf μ w := by
      intro w hw
      obtain ⟨s, hs, hsw⟩ := exists_lt_of_csInf_lt hne (lt_of_le_of_lt (hq ▸ hqv) hw)
      exact le_trans hs ((cdf μ).mono hsw.le)
    have hrc : Tendsto (cdf μ) (nhdsWithin v (Ioi v)) (nhds (cdf μ v)) :=
      ((cdf μ).right_continuous v).mono Ioi_subset_Ici_self
    exact ge_of_tendsto hrc (eventually_nhdsWithin_of_forall fun w hw => hup w hw)
  · intro h
    rw [hq]
    exact csInf_le hbdd h

private lemma quantile_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] {p q : ℝ} (hp0 : 0 < p)
    (hq1 : q < 1) (hpq : p ≤ q) : ResAllocGaps.quantile μ p ≤ ResAllocGaps.quantile μ q := by
  rw [quantile_le_iff μ hp0 (lt_of_le_of_lt hpq hq1)]
  exact le_trans hpq ((quantile_le_iff μ (lt_of_lt_of_le hp0 hpq) hq1 _).mp le_rfl)

/-- `U` is monotone on `(1, ∞)`. -/
private lemma U_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] {s t : ℝ} (hs : 1 < s) (hst : s ≤ t) :
    U μ s ≤ U μ t := by
  unfold U
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  apply quantile_mono μ
  · rw [sub_pos, div_lt_one hs0]; exact hs
  · have : 0 < 1 / t := by positivity
    linarith
  · have : 1 / t ≤ 1 / s := one_div_le_one_div_of_le hs0 hst
    linarith

/-- The limit function `D_γ(y)`. -/
private noncomputable def Dg (γ y : ℝ) : ℝ := if γ = 0 then Real.log y else (y ^ γ - 1) / γ


section ERVtheory
variable {Uf a : ℝ → ℝ} {γ : ℝ}

/-- An abstract ERV hypothesis. -/
private def IsERV (Uf a : ℝ → ℝ) (γ : ℝ) : Prop :=
  (∀ t, 0 < a t) ∧ ∀ y : ℝ, 0 < y →
    Tendsto (fun t : ℝ => (Uf (t * y) - Uf t) / a t) atTop (nhds (Dg γ y))

private lemma Dg_two_pos (γ : ℝ) : 0 < Dg γ 2 := by
  unfold Dg
  split_ifs with h
  · exact Real.log_pos (by norm_num)
  · rcases lt_or_gt_of_ne h with hneg | hpos
    · apply div_pos_of_neg_of_neg _ hneg
      rw [sub_neg]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hneg
    · apply div_pos _ hpos
      rw [sub_pos]; exact Real.one_lt_rpow (by norm_num) hpos

/-- The auxiliary function `a` is regularly varying with index `γ`. -/
private lemma ERV.a_ratio (h : IsERV Uf a γ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ => a (t * x) / a t) atTop (nhds (x ^ γ)) := by
  obtain ⟨ha, hU⟩ := h
  have h1 := hU (x * 2) (by positivity)
  have h2 := hU x hx
  have h3 := (hU 2 two_pos).comp (tendsto_id.atTop_mul_const hx)
  have hlim : Tendsto (fun t : ℝ => ((Uf (t * (x * 2)) - Uf t) / a t - (Uf (t * x) - Uf t) / a t) /
      ((Uf (t * x * 2) - Uf (t * x)) / a (t * x))) atTop
      (nhds ((Dg γ (x * 2) - Dg γ x) / Dg γ 2)) :=
    (h1.sub h2).div h3 (Dg_two_pos γ).ne'
  have hval : (Dg γ (x * 2) - Dg γ x) / Dg γ 2 = x ^ γ := by
    have h2pos := Dg_two_pos γ
    unfold Dg at h2pos ⊢
    split_ifs with hγ
    · subst hγ
      rw [Real.log_mul hx.ne' two_ne_zero, Real.rpow_zero]
      have : Real.log 2 ≠ 0 := by simp at h2pos ⊢; linarith
      field_simp; ring
    · simp only [hγ, if_false] at h2pos
      rw [Real.mul_rpow hx.le zero_le_two]
      have hne : (2 : ℝ) ^ γ - 1 ≠ 0 := by
        intro h0; rw [h0, zero_div] at h2pos; exact lt_irrefl _ h2pos
      field_simp
      ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [h3.eventually (lt_mem_nhds (Dg_two_pos γ))] with t ht
  simp only [Function.comp, id] at ht
  have hne : Uf (t * x * 2) - Uf (t * x) ≠ 0 := by
    intro h0; rw [h0, zero_div] at ht; exact lt_irrefl _ ht
  have hat := ha t
  have hatx := ha (t * x)
  rw [show t * (x * 2) = t * x * 2 by ring]
  field_simp
  ring

end ERVtheory


/-- Gumbel case: `U(t)/a(t) → ∞` when `U` is eventually nonnegative. -/
private lemma ERV.gumbel {Uf a : ℝ → ℝ} (h : IsERV Uf a 0) (hpos : ∀ᶠ t in atTop, 0 ≤ Uf t) :
    Tendsto (fun t => Uf t / a t) atTop atTop := by
  have ha := h.1
  set c := Real.log 2 with hcdef
  have hc : 0 < c := Real.log_pos (by norm_num)
  have he : Tendsto (fun t : ℝ => (Uf (t * 2) - Uf t) / a t) atTop (nhds c) := by
    have := h.2 2 two_pos; unfold Dg at this; simpa using this
  have hr : Tendsto (fun t : ℝ => a t / a (t * 2)) atTop (nhds 1) := by
    have := (ERV.a_ratio h two_pos).inv₀ (by simp)
    rw [Real.rpow_zero, inv_one] at this
    refine this.congr (fun t => ?_)
    rw [inv_div]
  rw [tendsto_atTop]
  intro M
  set M' := max M 1 with hM'
  have hM'1 : 1 ≤ M' := le_max_right _ _
  set δ := c / (8 * M' + 2 * c) with hδ
  have hδpos : 0 < δ := by positivity
  have hδ1 : δ < 1 := by rw [hδ, div_lt_one (by positivity)]; linarith
  set w := c / 2 * (1 - δ) / δ with hw
  have hwM : 2 * M' ≤ w := by
    rw [hw, hδ]
    rw [le_div_iff₀ (by positivity)]
    field_simp
    nlinarith
  have hwδ : w * δ = c / 2 * (1 - δ) := by rw [hw]; field_simp
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((hr.eventually (lt_mem_nhds (show 1 - δ < 1 by linarith))).and
      ((he.eventually (lt_mem_nhds (show c / 2 < c by linarith))).and hpos))
  set t0 := max T 1 with ht0
  have ht0pos : 0 < t0 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hrec : ∀ t, t0 ≤ t → (Uf t / a t + c / 2) * (1 - δ) ≤ Uf (2 * t) / a (2 * t) := by
    intro t ht
    obtain ⟨hr1, he1, hp1⟩ := hT t (le_trans (le_max_left _ _) ht)
    have hat := ha t
    have hat2 := ha (t * 2)
    have hid : Uf (2 * t) / a (2 * t) = (Uf t / a t + (Uf (t * 2) - Uf t) / a t) * (a t / a (t * 2)) := by
      rw [show 2 * t = t * 2 by ring]; field_simp; ring
    rw [hid]
    have hW : 0 ≤ Uf t / a t := div_nonneg hp1 hat.le
    calc (Uf t / a t + c / 2) * (1 - δ) ≤ (Uf t / a t + c / 2) * (a t / a (t * 2)) := by
          gcongr
      _ ≤ (Uf t / a t + (Uf (t * 2) - Uf t) / a t) * (a t / a (t * 2)) := by
          gcongr
  have hblock : ∀ m : ℕ, ∀ s ∈ Icc (2 ^ m * t0) (2 ^ (m + 1) * t0),
      w * (1 - (1 - δ) ^ m) ≤ Uf s / a s := by
    intro m
    induction m with
    | zero =>
      intro s hs
      simp only [pow_zero, sub_self, mul_zero, one_mul] at hs ⊢
      exact div_nonneg (hT s (le_trans (le_max_left _ _) hs.1)).2.2 (ha s).le
    | succ m ih =>
      intro s hs
      have hs2 : s / 2 ∈ Icc (2 ^ m * t0) (2 ^ (m + 1) * t0) := by
        obtain ⟨h1, h2⟩ := hs
        constructor
        · rw [le_div_iff₀ two_pos]; rw [pow_succ] at h1; linarith
        · rw [div_le_iff₀ two_pos]; rw [pow_succ] at h2; linarith
      have hge : t0 ≤ s / 2 := by
        have := hs2.1
        have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
        nlinarith
      have h1 := hrec (s / 2) hge
      rw [show 2 * (s / 2) = s by ring] at h1
      have h2 := ih (s / 2) hs2
      have h1δ : 0 ≤ 1 - δ := by linarith
      calc w * (1 - (1 - δ) ^ (m + 1)) = (w * (1 - (1 - δ) ^ m) + c / 2) * (1 - δ) := by
            rw [pow_succ]; linear_combination hwδ
        _ ≤ (Uf (s / 2) / a (s / 2) + c / 2) * (1 - δ) := by gcongr
        _ ≤ Uf s / a s := h1
  obtain ⟨m0, hm0⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num)
    (show 1 - δ < 1 by linarith)
  rw [eventually_atTop]
  refine ⟨2 ^ m0 * t0, fun t ht => ?_⟩
  have ht1 : 1 ≤ t / t0 := by
    rw [le_div_iff₀ ht0pos, one_mul]
    have : (1 : ℝ) ≤ 2 ^ m0 := one_le_pow₀ (by norm_num)
    nlinarith
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near ht1 (show (1 : ℝ) < 2 by norm_num)
  have hmem : t ∈ Icc (2 ^ m * t0) (2 ^ (m + 1) * t0) := by
    constructor
    · rw [le_div_iff₀ ht0pos] at hm1; linarith
    · rw [div_lt_iff₀ ht0pos] at hm2; linarith
  have hmm : m0 ≤ m := by
    by_contra hc
    push Not at hc
    have : (2 : ℝ) ^ (m + 1) ≤ 2 ^ m0 := pow_le_pow_right₀ (by norm_num) hc
    rw [div_lt_iff₀ ht0pos] at hm2
    nlinarith
  have hb := hblock m t hmem
  have hpm : (1 - δ) ^ m ≤ (1 - δ) ^ m0 := pow_le_pow_of_le_one (by linarith) (by linarith) hmm
  have : w * (1 - 1 / 2) ≤ w * (1 - (1 - δ) ^ m) := by
    have hw0 : 0 ≤ w := by linarith
    gcongr; linarith
  have : M ≤ M' := le_max_left _ _
  linarith

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF 0)) :
    ∀ c : ℝ, 0 < c → Tendsto (fun t : ℝ => U μ (c * t) / U μ t) atTop (nhds 1) := by
  intro c hc
  obtain ⟨a, ha, hU⟩ := quantile_ERV μ 0 hD
  have h : IsERV (U μ) a 0 := ⟨ha, hU⟩
  have hposN := U_eventually_pos μ hμ 0 hD
  obtain ⟨N, hN⟩ := eventually_atTop.mp hposN
  have hposR : ∀ᶠ t : ℝ in atTop, 0 ≤ U μ t := by
    filter_upwards [eventually_ge_atTop ((N : ℝ) + 2)] with t ht
    have h1 := hN (N + 2) (by omega)
    push_cast at h1
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    exact h1.le.trans (U_mono μ (by linarith) ht)
  have hG := ERV.gumbel h hposR
  have hinv : Tendsto (fun t => a t / U μ t) atTop (nhds 0) := by
    have := hG.inv_tendsto_atTop
    refine this.congr (fun t => ?_)
    simp only [Pi.inv_apply, inv_div]
  have hpos' : ∀ᶠ t : ℝ in atTop, 0 < U μ t := by
    filter_upwards [hG.eventually (eventually_gt_atTop 0)] with t ht
    have := ha t
    by_contra hc'
    push Not at hc'
    have : U μ t / a t ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc' this.le
    linarith
  have he : Tendsto (fun t : ℝ => (U μ (t * c) - U μ t) / a t) atTop (nhds (Real.log c)) := by
    have := hU c hc; simpa using this
  have := (tendsto_const_nhds (x := (1 : ℝ))).add (he.mul hinv)
  rw [mul_zero, add_zero] at this
  refine this.congr' ?_
  filter_upwards [hpos'] with t ht
  have := ha t
  rw [mul_comm c t]
  field_simp
  ring
