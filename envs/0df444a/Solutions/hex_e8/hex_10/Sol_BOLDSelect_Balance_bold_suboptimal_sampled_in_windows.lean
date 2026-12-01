-- Prove2me | solution 1 for BOLDSelect.Balance.bold_suboptimal_sampled_in_windows
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T01:20:58.889029+00:00
-- url     : https://prove2.me/submissions/efb081ab-7509-4a3f-b7bb-c5c50c2e3ea6

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_10.hex_ad.Thm_BOLDSelect_Balance_sampleMean_mem
import Theorems.hex_f0.hex_c6.Thm_BOLDSelect_Balance_sampleMean_tendsto
import Theorems.hex_ce.hex_6a.Thm_BOLDSelect_Balance_sampleCount_sum
import Theorems.hex_27.hex_ea.Thm_BOLDSelect_Balance_bold_same_order_of_consistent
import Theorems.hex_ac.hex_94.Thm_BOLDSelect_Balance_argmaxSet_eventually_singleton
import Theorems.hex_a7.hex_b4.Thm_BOLDSelect_Balance_bold_total_balance_of_consistent_strict
import Theorems.hex_ca.hex_a1.Thm_BOLDSelect_Balance_balanceTerm_mono_counts
import Theorems.hex_ea.hex_88.Thm_BOLDSelect_Balance_balanceTerm_uniform_continuity
import Theorems.hex_0d.hex_11.Thm_BOLDSelect_Balance_balanceTerm_strict_gap

open MeasureTheory Filter Topology Set
open scoped ENNReal
open BOLDSelect.Balance


private lemma lam_step (A B A' B' : ℕ) (hA : A ≤ A') (hA' : A' ≤ A + 1) (hB : B ≤ B') (hB' : B' ≤ B + 1)
    (hsum : A' + B' ≤ A + B + 1) (hpos : 0 < A + B) :
    |(B' : ℝ) / (A' + B') - B / (A + B)| ≤ 1 / (A + B) := by
  have hS : (0 : ℝ) < A + B := by exact_mod_cast hpos
  have hS' : (0 : ℝ) < A' + B' := by
    have : (A : ℝ) + B ≤ A' + B' := by
      have : A + B ≤ A' + B' := by omega
      exact_mod_cast this
    linarith
  have rA : (A : ℝ) ≤ A' := by exact_mod_cast hA
  have rA' : (A' : ℝ) ≤ A + 1 := by exact_mod_cast hA'
  have rB : (B : ℝ) ≤ B' := by exact_mod_cast hB
  have rB' : (B' : ℝ) ≤ B + 1 := by exact_mod_cast hB'
  have rsum : (A' : ℝ) + B' ≤ A + B + 1 := by exact_mod_cast hsum
  have a0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have b0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have key : |(B' : ℝ) * (A + B) - (A' + B') * B| ≤ A' + B' := by
    rw [abs_le]; constructor
    · nlinarith [mul_le_mul_of_nonneg_right rA' b0, mul_le_mul_of_nonneg_right rB a0]
    · nlinarith [mul_le_mul_of_nonneg_right rB' a0, mul_le_mul_of_nonneg_right rA b0]
  rw [div_sub_div _ _ hS'.ne' hS.ne', abs_div, abs_of_pos (mul_pos hS' hS),
    div_le_div_iff₀ (mul_pos hS' hS) hS]
  nlinarith

private lemma sampleCount_succ' {M : ℕ} (xs : ℕ → Fin M) (n : ℕ) (x : Fin M) :
    sampleCount xs (n + 1) x = sampleCount xs n x + if xs n = x then 1 else 0 := by
  unfold sampleCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

private lemma sampleCount_const_of {M : ℕ} (xs : ℕ → Fin M) (z : Fin M) (t s : ℕ) (hts : t ≤ s)
    (h : ∀ m, t ≤ m → m < s → xs m ≠ z) : sampleCount xs s z = sampleCount xs t z := by
  induction s, hts using Nat.le_induction with
  | base => rfl
  | succ s hs ih =>
    rw [sampleCount_succ', if_neg (h s hs (Nat.lt_succ_self s)), add_zero]
    exact ih (fun m h1 h2 => h m h1 (h2.trans (Nat.lt_succ_self s)))

private lemma sampleCount_mono'' {M : ℕ} (xs : ℕ → Fin M) (z : Fin M) {t n : ℕ} (h : t ≤ n) :
    sampleCount xs t z ≤ sampleCount xs n z := by
  unfold sampleCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))



private lemma lam_drop (A A' B n S ε : ℝ) (hn : 0 < n) (hS : 0 < S) (hε : 0 < ε)
    (hB : n ≤ S * B) (hd : ε * n / 2 ≤ A' - A) (hA : 0 ≤ A)
    (h1 : A + B ≤ n) (h2 : A' + B ≤ n) :
    B / (A' + B) + ε / (2 * S) ≤ B / (A + B) := by
  have hB0 : 0 < B := by
    by_contra h; push Not at h; nlinarith
  have hd0 : 0 ≤ A' - A := le_trans (by positivity) hd
  have hAB : 0 < A + B := by linarith
  have hAB' : 0 < A' + B := by linarith
  have key : B / (A + B) - B / (A' + B) = B * (A' - A) / ((A + B) * (A' + B)) := by
    field_simp; ring
  have hden : (A + B) * (A' + B) ≤ n * n := mul_le_mul h1 h2 hAB'.le hn.le
  have hnum : (n / S) * (ε * n / 2) ≤ B * (A' - A) :=
    mul_le_mul (by rw [div_le_iff₀ hS]; linarith) hd (by positivity) hB0.le
  have : ε / (2 * S) ≤ B * (A' - A) / ((A + B) * (A' + B)) := by
    rw [le_div_iff₀ (by positivity)]
    calc ε / (2 * S) * ((A + B) * (A' + B)) ≤ ε / (2 * S) * (n * n) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
      _ = (n / S) * (ε * n / 2) := by field_simp
      _ ≤ _ := hnum
  linarith

private lemma sampleCount_pair_le {M : ℕ} (xs : ℕ → Fin M) (t : ℕ) (a b : Fin M) (hab : a ≠ b) :
    sampleCount xs t a + sampleCount xs t b ≤ t := by
  have h := sampleCount_sum xs t
  have : ∑ x ∈ ({a, b} : Finset (Fin M)), sampleCount xs t x ≤ ∑ x, sampleCount xs t x :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_pair hab] at this
  omega

theorem solution
    {M : ℕ} (hM : 2 < M)
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (hS : ∀ z, ∀ q ∈ Θ z, ∀ u v, (u, q) ∈ effDom Fam z → (v, q) ∈ effDom Fam z → u < v →
      rateD Fam z u q < rateD Fam z v q)
    (w : Fin M → ℕ → ℝ) (hwΘ : ∀ x k, w x k ∈ Θ x)
    (hLLN : ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, w x j) / (k : ℝ)) atTop
      (𝓝 (μ x)))
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (xs : ℕ → Fin M)
    (hxs : IsBOLD Fam θ0 w xs)
    (hcons : ∀ x : Fin M, Tendsto (fun n => sampleCount xs n x) atTop atTop) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∃ t : ℕ, (1 - ε) * (n : ℝ) ≤ t ∧ t ≤ n ∧ xs t ≠ xstar := by
  classical
  intro ε0 hε0
  set ε := min ε0 (1 / 2) with hεdef
  have hε : 0 < ε := lt_min hε0 (by norm_num)
  have hε1 : ε ≤ 1 / 2 := min_le_right _ _
  have hεε : ε ≤ ε0 := min_le_left _ _
  set N : ℕ → Fin M → ℕ := fun n => sampleCount xs n with hNdef
  set θ : ℕ → Fin M → ℝ := fun n => sampleMean θ0 w xs n with hθdef
  have hθΘ : ∀ n x, θ n x ∈ Θ x := fun n x =>
    sampleMean_mem θ0 w xs x (Θ x) (hΘ.1 x).2.1 (hθ0 x) (hwΘ x) n
  have hμH : ∀ x, μ x ∈ Ioo (a x) (b x) := fun x => (hH x).2
  have hlim : ∀ x, Tendsto (fun n => θ n x) atTop (𝓝 (μ x)) := fun x =>
    sampleMean_tendsto θ0 w xs x (μ x) (hLLN x) (hcons x)
  have hord := bold_same_order_of_consistent hM Fam hFam μ hμ a b hH Θ hΘ hA1 hA2 hA3 w hwΘ hLLN
    θ0 hθ0 xs hxs hcons
  have harg := argmaxSet_eventually_singleton θ μ hlim xstar hxstar
  have hΔ := bold_total_balance_of_consistent_strict hM Fam hFam μ hμ xstar hxstar a b hH Θ hΘ
    hA1 hA2 hA3 hS w hwΘ hLLN θ0 hθ0 xs hxs hcons
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  -- sample sizes of the same order, in real form
  have hK : ∀ x x', ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, (N n x : ℝ) ≤ K * N n x' := by
    intro x x'
    obtain ⟨B, hB1, hB2⟩ := exists_between (hord x x')
    refine ⟨B.toReal, ENNReal.toReal_nonneg, ?_⟩
    filter_upwards [eventually_lt_of_limsup_lt hB1, (hcons x').eventually_gt_atTop 0] with n hn hp
    have h0 : (N n x' : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp.ne'
    have h1 := (ENNReal.div_le_iff h0 (ENNReal.natCast_ne_top _)).1 hn.le
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hB2.ne (ENNReal.natCast_ne_top _)) h1
    simpa [ENNReal.toReal_mul] using h2
  choose K hK0 hKe using hK
  set B := 1 + ∑ y, (K y xstar + K xstar y) with hBdef
  have hKB : ∀ y, K y xstar ≤ B ∧ K xstar y ≤ B := by
    intro y
    have hs : K y xstar + K xstar y ≤ ∑ y, (K y xstar + K xstar y) :=
      Finset.single_le_sum (f := fun y => K y xstar + K xstar y)
        (fun z _ => add_nonneg (hK0 z xstar) (hK0 xstar z)) (Finset.mem_univ y)
    constructor <;> linarith [hK0 y xstar, hK0 xstar y]
  have hB1 : 1 ≤ B := by
    have := Finset.sum_nonneg (fun z (_ : z ∈ Finset.univ) => add_nonneg (hK0 z xstar) (hK0 xstar z))
    linarith
  set l0 := 1 / (1 + B)
  set l1 := B / (1 + B)
  have hl0 : 0 < l0 := by positivity
  have hl1 : l1 < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hlamI : ∀ᶠ n in atTop, ∀ y, (N n y : ℝ) / (N n xstar + N n y) ∈ Icc l0 l1 := by
    rw [eventually_all]; intro y
    filter_upwards [hKe y xstar, hKe xstar y, (hcons xstar).eventually_gt_atTop 0] with n h1 h2 h3
    have hA : (0 : ℝ) < N n xstar := by exact_mod_cast h3
    have hB0 : (0 : ℝ) ≤ N n y := Nat.cast_nonneg _
    have e1 : (N n y : ℝ) ≤ B * N n xstar :=
      h1.trans (mul_le_mul_of_nonneg_right (hKB y).1 hA.le)
    have e2 : (N n xstar : ℝ) ≤ B * N n y :=
      h2.trans (mul_le_mul_of_nonneg_right (hKB y).2 hB0)
    have hS' : (0 : ℝ) < N n xstar + N n y := by linarith
    constructor
    · show 1 / (1 + B) ≤ (N n y : ℝ) / (N n xstar + N n y)
      rw [div_le_div_iff₀ (by positivity) hS']; nlinarith
    · show (N n y : ℝ) / (N n xstar + N n y) ≤ B / (1 + B)
      rw [div_le_div_iff₀ hS' (by positivity)]; nlinarith
  haveI : Nontrivial (Fin M) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨y0, hy0x⟩ := exists_ne xstar
  -- linear growth of `N_{y0}`
  set S := (∑ x, K x y0) + 1
  have hS0 : 0 < S := by
    have := Finset.sum_nonneg (fun x (_ : x ∈ Finset.univ) => hK0 x y0); positivity
  have hcount : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ S * N n y0 := by
    filter_upwards [eventually_all.2 fun x => hKe x y0] with n hn
    have hs := congrArg (Nat.cast : ℕ → ℝ) (sampleCount_sum xs n)
    push_cast at hs
    have h1 : (n : ℝ) ≤ ∑ x, K x y0 * N n y0 := by
      rw [← hs]; exact Finset.sum_le_sum fun x _ => hn x
    rw [← Finset.sum_mul] at h1
    have : (0 : ℝ) ≤ N n y0 := Nat.cast_nonneg _
    nlinarith
  -- notation for the terms
  set Tm : Fin M → (Fin M → ℕ) → (Fin M → ℝ) → ℝ≥0∞ := fun y N' θ' =>
    rateE Fam xstar (root Fam N' θ' xstar y) (θ' xstar) / rateE Fam y (root Fam N' θ' xstar y) (θ' y)
    with hTmdef
  have hsum : ∀ N' θ', balanceSum Fam N' θ' xstar = ∑ y ∈ Finset.univ.erase xstar, Tm y N' θ' :=
    fun _ _ => rfl
  have hmono : ∀ (t : ℕ) (N1 N2 : Fin M → ℕ) (y : Fin M), y ≠ xstar → θ t y < θ t xstar →
      N1 xstar ≤ N2 xstar → N2 y ≤ N1 y → 0 < N2 xstar →
      Tm y N2 (θ t) ≤ Tm y N1 (θ t) := by
    intro t N1 N2 y hy hlt h1 h2 h3
    obtain ⟨hib, hmb⟩ := hΘ.2.1 xstar _ (hθΘ t xstar)
    obtain ⟨hix, hmx⟩ := hΘ.2.1 y _ (hθΘ t y)
    have hdb : ∀ u ∈ Icc (θ t y) (θ t xstar), (u, θ t xstar) ∈ effDom Fam xstar := fun u hu =>
      hΘ.2.2 xstar y _ (hθΘ t xstar) _ (hθΘ t y) u (by rw [uIcc_comm, uIcc_of_le hlt.le]; exact hu)
    have hdx : ∀ u ∈ Icc (θ t y) (θ t xstar), (u, θ t y) ∈ effDom Fam y := fun u hu =>
      hΘ.2.2 y xstar _ (hθΘ t y) _ (hθΘ t xstar) u (by rw [uIcc_of_le hlt.le]; exact hu)
    exact balanceTerm_mono_counts Fam hFam N1 N2 (θ t) xstar y hlt hib hmb hix hmx hdb hdx
      (fun u hu v hv huv => hS xstar _ (hθΘ t xstar) u v (hdb u hu) (hdb v hv) huv)
      (fun u hu v hv huv => hS y _ (hθΘ t y) u v (hdx u hu) (hdx v hv) huv) h1 h2 h3
  -- the strict gap
  set δ := ε / (2 * S)
  have hδ : 0 < δ := by positivity
  have hG : ∀ y, ∃ r2 > 0, ∃ η > 0, y ≠ xstar → ∀ (N N' : Fin M → ℕ) (θ : Fin M → ℝ),
      θ xstar ∈ Icc (μ xstar - r2) (μ xstar + r2) → θ y ∈ Icc (μ y - r2) (μ y + r2) →
      (N y : ℝ) / (N xstar + N y) ∈ Icc l0 l1 → (N' y : ℝ) / (N' xstar + N' y) ∈ Icc l0 l1 →
      (N y : ℝ) / (N xstar + N y) + δ ≤ (N' y : ℝ) / (N' xstar + N' y) →
      Tm y N θ + ENNReal.ofReal η ≤ Tm y N' θ := by
    intro y
    by_cases hy : y = xstar
    · exact ⟨1, one_pos, 1, one_pos, fun h => absurd hy h⟩
    obtain ⟨r2, hr2, h⟩ := balanceTerm_strict_gap Fam hFam μ Θ a b hΘ hA2 hS xstar y
      (hxstar y hy) (hμH xstar) (hμH y) l0 l1 hl0 hl1
    obtain ⟨η, hη, h'⟩ := h δ hδ
    exact ⟨r2, hr2, η, hη, fun _ => h'⟩
  choose r2 hr2 ηg hηg hGap using hG
  haveI : Nonempty (Fin M) := ⟨xstar⟩
  obtain ⟨y1, hy1⟩ := Finite.exists_min ηg
  set η0 := ηg y1
  have hη0 : 0 < η0 := hηg y1
  set ε' := η0 / (4 * M)
  have hε' : 0 < ε' := by positivity
  -- uniform continuity
  have hUC : ∀ y, ∃ r > 0, ∃ η > 0, y ≠ xstar → ∀ (N N' : Fin M → ℕ) (θ θ' : Fin M → ℝ),
      θ xstar ∈ Icc (μ xstar - r) (μ xstar + r) → θ y ∈ Icc (μ y - r) (μ y + r) →
      θ' xstar ∈ Icc (μ xstar - r) (μ xstar + r) → θ' y ∈ Icc (μ y - r) (μ y + r) →
      (N y : ℝ) / (N xstar + N y) ∈ Icc l0 l1 → (N' y : ℝ) / (N' xstar + N' y) ∈ Icc l0 l1 →
      |(N y : ℝ) / (N xstar + N y) - (N' y : ℝ) / (N' xstar + N' y)| < η →
      |θ xstar - θ' xstar| < η → |θ y - θ' y| < η →
      Tm y N θ ≤ Tm y N' θ' + ENNReal.ofReal ε' := by
    intro y
    by_cases hy : y = xstar
    · exact ⟨1, one_pos, 1, one_pos, fun h => absurd hy h⟩
    obtain ⟨r, hr, h⟩ := balanceTerm_uniform_continuity Fam hFam μ Θ a b hΘ hA2 hS xstar y
      (hxstar y hy) (hμH xstar) (hμH y) l0 l1 hl0 hl1
    obtain ⟨η, hη, h'⟩ := h ε' hε'
    exact ⟨r, hr, η, hη, fun _ => h'⟩
  choose r hr ηu hηu hU using hUC
  -- the good event
  have hbox : ∀ (c : ℝ) (x : Fin M), 0 < c → ∀ᶠ n in atTop, θ n x ∈ Icc (μ x - c) (μ x + c) :=
    fun c x hc => hlim x (Icc_mem_nhds (by linarith) (by linarith))
  have hnear : ∀ (c : ℝ) (x : Fin M), 0 < c → ∀ᶠ n in atTop, |θ n x - μ x| < c := by
    intro c x hc
    filter_upwards [(Metric.tendsto_nhds.1 (hlim x)) c hc] with n hn
    rwa [Real.dist_eq] at hn
  have hgood : ∀ᶠ n in atTop,
      (∀ y, y ≠ xstar → θ n xstar ∈ Icc (μ xstar - r y) (μ xstar + r y) ∧
        θ n y ∈ Icc (μ y - r y) (μ y + r y) ∧
        θ n xstar ∈ Icc (μ xstar - r2 y) (μ xstar + r2 y) ∧
        θ n y ∈ Icc (μ y - r2 y) (μ y + r2 y) ∧
        |θ n xstar - μ xstar| < ηu y / 2 ∧ |θ n y - μ y| < ηu y / 2 ∧ θ n y < θ n xstar) ∧
      (∀ y, (N n y : ℝ) / (N n xstar + N n y) ∈ Icc l0 l1) ∧ 0 < N n xstar ∧
      (n : ℝ) ≤ S * N n y0 ∧
      balanceSum Fam (N n) (θ n) xstar ≤ 1 + ENNReal.ofReal (η0 / 4) ∧
      1 ≤ balanceSum Fam (N n) (θ n) xstar + ENNReal.ofReal (η0 / 4) := by
    have hq : 0 < η0 / 4 := by positivity
    have hT := (ENNReal.tendsto_nhds ENNReal.one_ne_top).1 hΔ (ENNReal.ofReal (η0 / 4))
      (ENNReal.ofReal_pos.2 hq)
    refine Eventually.and ?_ (hlamI.and (((hcons xstar).eventually_gt_atTop 0).and
      (hcount.and ?_)))
    · rw [eventually_all]; intro y
      by_cases hy : y = xstar
      · exact Eventually.of_forall fun _ h => absurd hy h
      have hmid1 : μ y < (μ y + μ xstar) / 2 := by linarith [hxstar y hy]
      have hmid2 : (μ y + μ xstar) / 2 < μ xstar := by linarith [hxstar y hy]
      have e5 : ∀ᶠ n in atTop, θ n y < θ n xstar := by
        filter_upwards [(hlim y).eventually (gt_mem_nhds hmid1),
          (hlim xstar).eventually (lt_mem_nhds hmid2)] with n h1 h2
        linarith
      filter_upwards [hbox _ xstar (hr y), hbox _ y (hr y), hbox _ xstar (hr2 y), hbox _ y (hr2 y),
        hnear _ xstar (half_pos (hηu y)), hnear _ y (half_pos (hηu y)), e5] with n h1 h2 h3 h4 h5 h6 h7 _
      exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
    · filter_upwards [hT] with n hn
      exact ⟨hn.2, tsub_le_iff_right.1 hn.1⟩
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 hgood
  have hbig : ∀ᶠ n : ℕ in atTop, 2 / ε + 2 * n0 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hbig] with n hn
  have hn0r : (0 : ℝ) ≤ n0 := Nat.cast_nonneg _
  have h2e : 0 ≤ 2 / ε := by positivity
  have hnpos : (0 : ℝ) < n := by
    have : 0 < 2 / ε := by positivity
    linarith
  by_contra hno
  push Not at hno
  set s := ⌈(1 - ε) * (n : ℝ)⌉₊ with hsdef
  have hs1 : (1 - ε) * (n : ℝ) ≤ s := Nat.le_ceil _
  have hs2 : (s : ℝ) < (1 - ε) * n + 1 := Nat.ceil_lt_add_one (by nlinarith)
  have hsn : s ≤ n := Nat.ceil_le.2 (by nlinarith)
  have hsn0 : n0 ≤ s := by
    have : (n0 : ℝ) ≤ s := by nlinarith
    exact_mod_cast this
  have hnn0 : n0 ≤ n := hsn0.trans hsn
  have hfree : ∀ m, s ≤ m → m < n → xs m = xstar := by
    intro m h1 h2
    refine hno m ?_ h2.le
    have : (s : ℝ) ≤ m := by exact_mod_cast h1
    nlinarith
  have hcy : ∀ y, y ≠ xstar → N n y = N s y := fun y hy =>
    sampleCount_const_of xs y s n hsn (fun m h1 h2 => by rw [hfree m h1 h2]; exact Ne.symm hy)
  have hsumdiff : ∑ y, ((N n y : ℝ) - N s y) = (n : ℝ) - s := by
    rw [Finset.sum_sub_distrib]
    have h1 := congrArg (Nat.cast : ℕ → ℝ) (sampleCount_sum xs n)
    have h2 := congrArg (Nat.cast : ℕ → ℝ) (sampleCount_sum xs s)
    push_cast at h1 h2
    simp only [N]; rw [h1, h2]
  have hxdiff : (N n xstar : ℝ) - N s xstar = (n : ℝ) - s := by
    rw [← hsumdiff, Finset.sum_eq_single xstar]
    · intro y _ hy; rw [hcy y hy, sub_self]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hgap_n : ε * n / 2 ≤ (n : ℝ) - s := by
    have : 2 ≤ ε * n := by
      have := (div_le_iff₀' hε).1 (le_trans (le_add_of_nonneg_right (by positivity)) hn)
      linarith
    linarith
  have Gs := hn0 s hsn0
  have Gn := hn0 n hnn0
  have hcx : N s xstar ≤ N n xstar := sampleCount_mono'' xs xstar hsn
  have hlam : (N n y0 : ℝ) / (N n xstar + N n y0) + δ ≤ (N s y0 : ℝ) / (N s xstar + N s y0) := by
    have p1 := sampleCount_pair_le xs s xstar y0 (Ne.symm hy0x)
    have p2 := sampleCount_pair_le xs n xstar y0 (Ne.symm hy0x)
    have hc : (N s y0 : ℝ) = N n y0 := by exact_mod_cast (hcy y0 hy0x).symm
    rw [hc]
    refine lam_drop _ _ _ n S ε hnpos hS0 hε Gn.2.2.2.1 (by rw [hxdiff]; exact hgap_n)
      (Nat.cast_nonneg _) ?_ ?_
    · rw [← hc]
      have : ((N s xstar + N s y0 : ℕ) : ℝ) ≤ s := by exact_mod_cast p1
      push_cast at this
      have : (s : ℝ) ≤ n := by exact_mod_cast hsn
      linarith
    · have : ((N n xstar + N n y0 : ℕ) : ℝ) ≤ n := by exact_mod_cast p2
      push_cast at this; linarith
  -- the decrease of the balance sum
  have hdec : ∀ y ∈ Finset.univ.erase xstar,
      Tm y (N n) (θ n) + (if y = y0 then ENNReal.ofReal η0 else 0) ≤
        Tm y (N s) (θ s) + ENNReal.ofReal ε' := by
    intro y hyE
    have hy := Finset.ne_of_mem_erase hyE
    obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := Gs.1 y hy
    obtain ⟨n1, n2, -, -, n5, n6, -⟩ := Gn.1 y hy
    have habs : ∀ (p q c e : ℝ), |p - c| < e / 2 → |q - c| < e / 2 → |p - q| < e := by
      intro p q c e h1 h2
      rw [abs_lt] at h1 h2 ⊢; constructor <;> linarith
    have huc := hU y hy (N n) (N n) (θ n) (θ s) n1 n2 s1 s2 (Gn.2.1 y) (Gn.2.1 y)
      (by rw [sub_self, abs_zero]; exact hηu y) (habs _ _ _ _ n5 s5) (habs _ _ _ _ n6 s6)
    have hny : N n y ≤ N s y := (hcy y hy).le
    have key : Tm y (N n) (θ s) + (if y = y0 then ENNReal.ofReal η0 else 0) ≤ Tm y (N s) (θ s) := by
      split_ifs with h
      · subst h
        have hg := hGap y hy (N n) (N s) (θ s) s3 s4 (Gn.2.1 y) (Gs.2.1 y) hlam
        have hη : ENNReal.ofReal η0 ≤ ENNReal.ofReal (ηg y) := ENNReal.ofReal_le_ofReal (hy1 y)
        calc Tm y (N n) (θ s) + ENNReal.ofReal η0 ≤ Tm y (N n) (θ s) + ENNReal.ofReal (ηg y) := by
              gcongr
          _ ≤ _ := hg
      · rw [add_zero]
        exact hmono s (N s) (N n) y hy s7 hcx hny Gn.2.2.1
    calc Tm y (N n) (θ n) + (if y = y0 then ENNReal.ofReal η0 else 0)
        ≤ Tm y (N n) (θ s) + ENNReal.ofReal ε' + (if y = y0 then ENNReal.ofReal η0 else 0) := by
          gcongr
      _ = Tm y (N n) (θ s) + (if y = y0 then ENNReal.ofReal η0 else 0) + ENNReal.ofReal ε' := by
          ring
      _ ≤ _ := by gcongr
  have hsumle : balanceSum Fam (N n) (θ n) xstar + ENNReal.ofReal η0 ≤
      balanceSum Fam (N s) (θ s) xstar + ENNReal.ofReal (η0 / 4) := by
    have h1 := Finset.sum_le_sum hdec
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq'] at h1
    simp only [Finset.mem_erase, ne_eq, hy0x, not_false_eq_true, Finset.mem_univ, and_self,
      ite_true, Finset.sum_const, nsmul_eq_mul] at h1
    rw [hsum, hsum]
    refine h1.trans (add_le_add_right ?_ _)
    have hc : ((Finset.univ.erase xstar).card : ℝ) ≤ M := by
      have := Finset.card_le_univ (Finset.univ.erase xstar)
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc ((Finset.univ.erase xstar).card : ℝ) * ε' ≤ M * ε' := mul_le_mul_of_nonneg_right hc hε'.le
      _ = η0 / 4 := by simp only [ε']; field_simp
  -- contradiction with `Δ → 1`
  have hq : (0 : ℝ) ≤ η0 / 4 := by positivity
  have c1 : 1 + ENNReal.ofReal (3 * η0 / 4) ≤ balanceSum Fam (N n) (θ n) xstar + ENNReal.ofReal η0 := by
    calc 1 + ENNReal.ofReal (3 * η0 / 4)
        ≤ balanceSum Fam (N n) (θ n) xstar + ENNReal.ofReal (η0 / 4) + ENNReal.ofReal (3 * η0 / 4) := by
          gcongr; exact Gn.2.2.2.2.2
      _ = balanceSum Fam (N n) (θ n) xstar + ENNReal.ofReal η0 := by
          rw [add_assoc, ← ENNReal.ofReal_add hq (by positivity)]; congr 2; ring
  have c2 : balanceSum Fam (N s) (θ s) xstar + ENNReal.ofReal (η0 / 4) ≤ 1 + ENNReal.ofReal (η0 / 2) := by
    calc balanceSum Fam (N s) (θ s) xstar + ENNReal.ofReal (η0 / 4)
        ≤ 1 + ENNReal.ofReal (η0 / 4) + ENNReal.ofReal (η0 / 4) := by gcongr; exact Gs.2.2.2.2.1
      _ = 1 + ENNReal.ofReal (η0 / 2) := by
          rw [add_assoc, ← ENNReal.ofReal_add hq hq]; congr 2; ring
  have c3 := (c1.trans hsumle).trans c2
  rw [ENNReal.add_le_add_iff_left ENNReal.one_ne_top, ENNReal.ofReal_le_ofReal_iff (by positivity)] at c3
  linarith

