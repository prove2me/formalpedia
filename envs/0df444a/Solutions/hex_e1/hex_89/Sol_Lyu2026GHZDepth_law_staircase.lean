-- Prove2me | solution 1 for Lyu2026GHZDepth.law_staircase
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T11:43:10.87149+00:00
-- url     : https://prove2.me/submissions/8b61904d-517b-4462-a4dd-b6a50db85514

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Theorems.hex_42.hex_1c.Thm_Lyu2026GHZDepth_lemma5_smallcut
import Theorems.hex_34.hex_10.Thm_Lyu2026GHZDepth_lemma6_balanced
import Theorems.hex_15.hex_0f.Thm_Lyu2026GHZDepth_choose_ge_entropy
import Theorems.hex_f5.hex_27.Thm_Lyu2026GHZDepth_sum_choose_le_entropy
import Theorems.hex_db.hex_c6.Thm_Lyu2026GHZDepth_Ystar_le_covVal
import Theorems.hex_9d.hex_7e.Thm_Lyu2026GHZDepth_isCovering_one
import Mathlib

open Finset Filter Topology

namespace LGHZ26Law

open Lyu2026GHZDepth

/-- The number of subsets of `Fin N` with at most `g` elements is `∑_{s ≤ g} C(N, s)`. -/
lemma card_small_sets (N g : ℕ) :
    ((univ : Finset (Finset (Fin N))).filter (fun A => A.card ≤ g)).card =
      ∑ s ∈ range (g + 1), N.choose s := by
  have h : (univ : Finset (Finset (Fin N))).filter (fun A => A.card ≤ g) =
      (range (g + 1)).biUnion (fun s => powersetCard s (univ : Finset (Fin N))) := by
    ext A; simp [mem_powersetCard]
  rw [h, card_biUnion]
  · simp [card_powersetCard]
  · intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro A hi hj
    rw [mem_powersetCard] at hi hj
    exact hij (hi.2.symm.trans hj.2)

/-- Cuts of size at most `g` number at most `2 ∑_{s ≤ g} C(N, s)`: the smaller side of such a
cut is a set of at most `g` qubits. -/
lemma card_smallcuts_le (N g : ℕ) :
    (((cutReps N).filter (fun A => cutSize A ≤ g)).card : ℝ) ≤
      2 * ∑ s ∈ range (g + 1), (N.choose s : ℝ) := by
  set S := (univ : Finset (Finset (Fin N))).filter (fun A => A.card ≤ g) with hSdef
  have hsub : (cutReps N).filter (fun A => cutSize A ≤ g) ⊆
      S ∪ S.image (fun A : Finset (Fin N) => Aᶜ) := by
    intro A hA
    rw [mem_filter] at hA
    rw [mem_union]
    have h2 := hA.2
    unfold cutSize at h2
    rcases min_le_iff.mp h2 with h | h
    · left; simp [S, h]
    · right
      rw [mem_image]
      refine ⟨Aᶜ, ?_, compl_compl A⟩
      simp only [S, mem_filter, mem_univ, true_and]
      rw [card_compl, Fintype.card_fin]; exact h
  have h1 : ((cutReps N).filter (fun A => cutSize A ≤ g)).card ≤ 2 * S.card := by
    calc _ ≤ (S ∪ S.image (fun A : Finset (Fin N) => Aᶜ)).card := card_le_card hsub
      _ ≤ S.card + (S.image (fun A : Finset (Fin N) => Aᶜ)).card := card_union_le _ _
      _ ≤ S.card + S.card := Nat.add_le_add_left card_image_le _
      _ = 2 * S.card := by ring
  have h2 : S.card = ∑ s ∈ range (g + 1), N.choose s := card_small_sets N g
  have h3 : (((cutReps N).filter (fun A => cutSize A ≤ g)).card : ℝ) ≤ 2 * (S.card : ℝ) := by
    exact_mod_cast h1
  rw [h2] at h3
  push_cast at h3
  exact h3

/-- Upper bound `Y* ≤ 2 · 2^{N H(g/N)}` from the small-cut covering (Lemma 5). -/
lemma Ystar_upper {N k : ℕ} (hk : 1 ≤ k) (h2g : 2 * (N / minBlocks N k) ≤ N) :
    Ystar N k ≤ 2 * (2 : ℝ) ^ ((N : ℝ) * binEntropy2 (((N / minBlocks N k : ℕ) : ℝ) / N)) := by
  have h5 := Ystar_le_covVal (lemma5_smallcut (N := N) hk)
  have hcov : covVal N (fun A => if cutSize A ≤ N / minBlocks N k then (1 : ℝ) else 0) =
      (((cutReps N).filter (fun A => cutSize A ≤ N / minBlocks N k)).card : ℝ) := by
    unfold covVal; rw [sum_boole]
  have hc := card_smallcuts_le N (N / minBlocks N k)
  have hs := sum_choose_le_entropy h2g
  rw [hcov] at h5
  linarith

/-- `Y* ≤ 2^N`, from the all-ones covering. -/
lemma Ystar_le_two_pow (N k : ℕ) : Ystar N k ≤ 2 ^ N := by
  have h := Ystar_le_covVal (isCovering_one N k)
  have hc : covVal N (fun _ => (1 : ℝ)) = ((cutReps N).card : ℝ) := by
    unfold covVal; simp
  have hcard : (cutReps N).card ≤ 2 ^ N := by
    have := card_le_univ (cutReps N)
    rw [Fintype.card_finset, Fintype.card_fin] at this
    exact this
  rw [hc] at h
  have : ((cutReps N).card : ℝ) ≤ 2 ^ N := by exact_mod_cast hcard
  linarith

lemma binEntropy2_eq (q : ℝ) : binEntropy2 q = Real.binEntropy q / Real.log 2 := by
  unfold binEntropy2 Real.binEntropy
  simp only [Real.logb, Real.log_inv]
  ring

lemma continuous_binEntropy2 : Continuous binEntropy2 := by
  have : binEntropy2 = fun q => Real.binEntropy q / Real.log 2 := funext binEntropy2_eq
  rw [this]
  exact Real.binEntropy_continuous.div_const _

/-- Two-sided bound on `(1/N) log₂ x*_k(N)` in terms of the binary entropy of `g/N`. -/
lemma key_bounds {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) (hm : 2 ≤ minBlocks N k) :
    binEntropy2 (((N / minBlocks N k : ℕ) : ℝ) / N) - 1 -
        ((minBlocks N k : ℝ) + 1 + Real.logb 2 (N + 1)) / N ≤
        (1 / (N : ℝ)) * Real.logb 2 (xstar N k) ∧
      (1 / (N : ℝ)) * Real.logb 2 (xstar N k) ≤
        binEntropy2 (((N / minBlocks N k : ℕ) : ℝ) / N) - 1 + 2 / N := by
  set m := minBlocks N k with hmdef
  set g := N / m with hgdef
  set H := binEntropy2 ((g : ℝ) / N) with hHdef
  set E := (N : ℝ) * H with hEdef
  set Y := Ystar N k with hYdef
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h2g : 2 * g ≤ N := by
    have h0 : g * m ≤ N := Nat.div_mul_le_self N m
    have h' : 2 * g ≤ g * m := by rw [mul_comm]; exact Nat.mul_le_mul_left g hm
    omega
  have hge : (2 : ℝ) ^ E / (N + 1) ≤ (N.choose g : ℝ) := choose_ge_entropy (Nat.div_le_self N m)
  have hlow : (N.choose g : ℝ) / 2 ^ m ≤ Y := lemma6_balanced hk hm
  have hup : Y ≤ 2 * (2 : ℝ) ^ E := Ystar_upper hk h2g
  have hY2N : Y ≤ 2 ^ N := Ystar_le_two_pow N k
  have hEpos : (0 : ℝ) < (2 : ℝ) ^ E := Real.rpow_pos_of_pos two_pos E
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  have hYlow : (2 : ℝ) ^ E / (N + 1) / 2 ^ m ≤ Y :=
    le_trans (div_le_div_of_nonneg_right hge h2m.le) hlow
  have hYpos : 0 < Y := lt_of_lt_of_le (by positivity) hYlow
  have hxdef : xstar N k = 2 * Y / (2 ^ N + 2 * Y) := rfl
  -- upper bound on x*
  have hxup : xstar N k ≤ (2 : ℝ) ^ (E + 2 - N) := by
    rw [hxdef]
    have e1 : (2 : ℝ) ^ (E + 2 - N) = 2 ^ E * 4 / 2 ^ N := by
      rw [Real.rpow_sub two_pos, Real.rpow_add two_pos, Real.rpow_natCast]
      norm_num
    rw [e1, div_le_div_iff₀ (by positivity) h2N]
    nlinarith
  -- lower bound on x*
  have hxlow : (2 : ℝ) ^ (E - N - m - 1) / (N + 1) ≤ xstar N k := by
    rw [hxdef]
    have e1 : (2 : ℝ) ^ (E - N - m - 1) = 2 ^ E / (2 ^ N * 2 ^ m * 2) := by
      rw [Real.rpow_sub two_pos, Real.rpow_sub two_pos, Real.rpow_sub two_pos,
        Real.rpow_natCast, Real.rpow_natCast, Real.rpow_one]
      field_simp
    rw [e1]
    have hN1 : (0 : ℝ) < N + 1 := by positivity
    have hYl : 2 ^ E ≤ Y * ((N + 1) * 2 ^ m) := by
      rw [div_div, div_le_iff₀ (by positivity)] at hYlow
      linarith
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos h2N h2m, mul_pos (mul_pos h2N h2m) hN1]
  have hxpos : 0 < xstar N k := lt_of_lt_of_le (by positivity) hxlow
  have hlogup : Real.logb 2 (xstar N k) ≤ E + 2 - N := by
    have := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hxpos (by positivity)).mpr hxup
    rwa [Real.logb_rpow two_pos (by norm_num)] at this
  have hloglow : E - N - m - 1 - Real.logb 2 (N + 1) ≤ Real.logb 2 (xstar N k) := by
    have := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hxpos).mpr hxlow
    rwa [Real.logb_div (by positivity) (by positivity),
      Real.logb_rpow two_pos (by norm_num)] at this
  have hinv : (0 : ℝ) ≤ 1 / N := by positivity
  constructor
  · have := mul_le_mul_of_nonneg_left hloglow hinv
    have eq : 1 / (N : ℝ) * (E - N - m - 1 - Real.logb 2 (N + 1)) =
        H - 1 - ((m : ℝ) + 1 + Real.logb 2 (N + 1)) / N := by
      rw [hEdef]; field_simp; ring
    linarith
  · have := mul_le_mul_of_nonneg_left hlogup hinv
    have eq : 1 / (N : ℝ) * (E + 2 - N) = H - 1 + 2 / N := by
      rw [hEdef]; field_simp; ring
    linarith

lemma minBlocks_eq {N k M : ℕ} (hk : 1 ≤ k) (h1 : (M - 1) * k < N) (h2 : N ≤ M * k) :
    minBlocks N k = M := by
  unfold minBlocks
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM; simp at h1 h2; omega
  apply Nat.div_eq_of_lt_le
  · rw [Nat.sub_one_mul] at h1
    have : k ≤ M * k := Nat.le_mul_of_pos_left k hM
    omega
  · rw [Nat.add_mul, one_mul]
    omega

end LGHZ26Law

open LGHZ26Law Lyu2026GHZDepth

theorem solution {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2) (hint : ∀ n : ℤ, 1 / α ≠ n) :
    Filter.Tendsto (fun N : ℕ => (1 / (N : ℝ)) * Real.logb 2 (xstar N ⌊α * N⌋₊)) Filter.atTop
      (nhds (-(1 - binEntropy2 (1 / (⌈1 / α⌉₊ : ℝ))))) := by
  set M := ⌈1 / α⌉₊ with hMdef
  have hia : (0 : ℝ) < 1 / α := by positivity
  have hMlt : (M : ℝ) - 1 < 1 / α := by
    have := Nat.ceil_lt_add_one hia.le; linarith
  have hMge : 1 / α ≤ M := Nat.le_ceil _
  have hMne : 1 / α ≠ M := by have := hint M; exact_mod_cast this
  have hMgt : 1 / α < M := lt_of_le_of_ne hMge hMne
  have hα2 : 2 < 1 / α := by rw [lt_div_iff₀ hα0]; linarith
  have hM3 : 3 ≤ M := by
    have h : (2 : ℝ) < M := by linarith
    have : 2 < M := by exact_mod_cast h
    omega
  have hMpos : (0 : ℝ) < M := by positivity
  have hMα : 1 < (M : ℝ) * α := by
    have := (div_lt_iff₀ hα0).mp hMgt; linarith
  have hM1α : ((M : ℝ) - 1) * α < 1 := by
    have := (lt_div_iff₀ hα0).mp hMlt; linarith
  set T : ℝ := max (max (1 / α) ((M : ℝ) / ((M : ℝ) * α - 1))) 1 with hTdef
  have hev : ∀ᶠ N : ℕ in atTop, T ≤ (N : ℝ) := by
    filter_upwards [eventually_ge_atTop ⌈T⌉₊] with N hN
    exact Nat.ceil_le.mp hN
  -- eventually `k ≥ 1` and `minBlocks N k = M`
  have hgood : ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ 1 ≤ ⌊α * N⌋₊ ∧ minBlocks N ⌊α * N⌋₊ = M := by
    filter_upwards [hev] with N hN
    have hT1 : (1 : ℝ) ≤ N := le_trans (le_max_right _ _) hN
    have hTa : 1 / α ≤ (N : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
    have hTb : (M : ℝ) / ((M : ℝ) * α - 1) ≤ (N : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    have hN1 : 1 ≤ N := by exact_mod_cast hT1
    have hNpos : (0 : ℝ) < N := by linarith
    have hαN : (1 : ℝ) ≤ α * N := by
      have := (div_le_iff₀ hα0).mp hTa; linarith
    set k := ⌊α * (N : ℝ)⌋₊ with hkdef
    have hk1 : 1 ≤ k := Nat.le_floor (by exact_mod_cast hαN)
    have hkle : (k : ℝ) ≤ α * N := Nat.floor_le (by positivity)
    have hkgt : α * N < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hM1 : 1 ≤ M := by omega
    have h1 : (M - 1) * k < N := by
      have hr : ((M : ℝ) - 1) * k < N := by
        have hM1' : (0 : ℝ) ≤ (M : ℝ) - 1 := by
          have : (1 : ℝ) ≤ M := by exact_mod_cast hM1
          linarith
        calc ((M : ℝ) - 1) * k ≤ ((M : ℝ) - 1) * (α * N) := mul_le_mul_of_nonneg_left hkle hM1'
          _ = (((M : ℝ) - 1) * α) * N := by ring
          _ < 1 * N := mul_lt_mul_of_pos_right hM1α hNpos
          _ = N := one_mul _
      have : (((M - 1) * k : ℕ) : ℝ) < N := by
        rw [Nat.cast_mul, Nat.cast_sub hM1]; push_cast; exact hr
      exact_mod_cast this
    have h2 : N ≤ M * k := by
      have hr : (N : ℝ) ≤ M * k := by
        have hpos : 0 < (M : ℝ) * α - 1 := by linarith
        have hb : (M : ℝ) ≤ N * ((M : ℝ) * α - 1) := (div_le_iff₀ hpos).mp hTb
        nlinarith
      exact_mod_cast hr
    exact ⟨hN1, hk1, minBlocks_eq hk1 h1 h2⟩
  -- the bounding sequences
  set q : ℕ → ℝ := fun N => ((N / M : ℕ) : ℝ) / N with hqdef
  set L := binEntropy2 (1 / (M : ℝ)) with hLdef
  have hq : Tendsto q atTop (nhds (1 / (M : ℝ))) := by
    have hlow : Tendsto (fun N : ℕ => 1 / (M : ℝ) - 1 / (N : ℝ)) atTop (nhds (1 / (M : ℝ))) := by
      have := (tendsto_const_nhds (x := 1 / (M : ℝ))).sub
        (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 1)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      have hfl : (N : ℝ) / M < ((N / M : ℕ) : ℝ) + 1 := by
        have := Nat.lt_floor_add_one ((N : ℝ) / M)
        rwa [Nat.floor_div_eq_div] at this
      simp only [hqdef]
      rw [le_div_iff₀ hNpos]
      have : (1 / (M : ℝ) - 1 / N) * N = N / M - 1 := by field_simp
      linarith
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      simp only [hqdef]
      rw [div_le_iff₀ hNpos]
      have := (Nat.cast_div_le (α := ℝ) (m := N) (n := M))
      have e : (N : ℝ) / M = 1 / M * N := by ring
      linarith
  have hH : Tendsto (fun N => binEntropy2 (q N)) atTop (nhds L) :=
    (continuous_binEntropy2.tendsto _).comp hq
  have hlogN : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 1) / N) atTop (nhds 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
    have hc : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have := h.comp hc
    refine this.congr ?_
    intro N
    simp only [Function.comp, pow_one]
    congr 1
    ring
  have hrest : Tendsto (fun N : ℕ => ((M : ℝ) + 1 + Real.logb 2 (N + 1)) / N) atTop (nhds 0) := by
    have h1 := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) ((M : ℝ) + 1)
    have h2 := hlogN.div_const (Real.log 2)
    have := h1.add h2
    rw [zero_div, add_zero] at this
    refine this.congr ?_
    intro N
    simp only [Real.logb]
    ring
  have hlo : Tendsto (fun N : ℕ => binEntropy2 (q N) - 1 - ((M : ℝ) + 1 + Real.logb 2 (N + 1)) / N)
      atTop (nhds (L - 1)) := by
    have := (hH.sub_const 1).sub hrest
    rwa [sub_zero] at this
  have hhi : Tendsto (fun N : ℕ => binEntropy2 (q N) - 1 + 2 / N) atTop (nhds (L - 1)) := by
    have := (hH.sub_const 1).add (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 2)
    rwa [add_zero] at this
  have htarget : -(1 - L) = L - 1 := by ring
  rw [htarget]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hgood] with N hN
    obtain ⟨hN1, hk1, hmb⟩ := hN
    have hm : 2 ≤ minBlocks N ⌊α * N⌋₊ := by rw [hmb]; omega
    have := (key_bounds hN1 hk1 hm).1
    rw [hmb] at this
    exact this
  · filter_upwards [hgood] with N hN
    obtain ⟨hN1, hk1, hmb⟩ := hN
    have hm : 2 ≤ minBlocks N ⌊α * N⌋₊ := by rw [hmb]; omega
    have := (key_bounds hN1 hk1 hm).2
    rw [hmb] at this
    exact this
