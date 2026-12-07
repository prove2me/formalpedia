-- Prove2me | solution 1 for PlatformCournot.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T21:08:58.78037+00:00
-- url     : https://prove2.me/submissions/62152ca7-b483-4ea3-abb2-f816a894af74

import Mathlib
import Definitions.hex_94.hex_77.Def_PlatformCournot_Assumption1
import Definitions.hex_95.hex_ac.Def_PlatformCournot_IsNash
import Definitions.hex_13.hex_ff.Def_PlatformCournot_poa
import Theorems.hex_a6.hex_f6.Thm_PlatformCournot_lemma_1
import Theorems.hex_bd.hex_ce.Thm_PlatformCournot_lemma_2
import Theorems.hex_f1.hex_41.Thm_PlatformCournot_appendix_A3_efficient_welfare

open PlatformCournot
open scoped ENNReal

private lemma integral_price_p2 {m : ℕ} (D : AffineDemand m) (j : Fin m) (d : ℝ) :
    ∫ z in (0 : ℝ)..d, D.price j z = D.α j * d - D.β j * d ^ 2 / 2 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) d,
      HasDerivAt (fun z => D.α j * z - D.β j * z ^ 2 / 2) (D.price j x) x := by
    intro x _
    have h1 : HasDerivAt (fun z : ℝ => D.α j * z) (D.α j * 1) x :=
      (hasDerivAt_id x).const_mul (D.α j)
    have h2 : HasDerivAt (fun z : ℝ => D.β j * z ^ 2 / 2) (D.β j * (2 * x ^ 1) / 2) x :=
      (((hasDerivAt_pow 2 x).const_mul (D.β j)).div_const 2)
    have hsub := h1.sub h2
    have heq : D.α j * 1 - D.β j * (2 * x ^ 1) / 2 = D.price j x := by
      unfold AffineDemand.price; ring
    rwa [heq] at hsub
  have hint : IntervalIntegrable (fun z => D.price j z) MeasureTheory.volume 0 d := by
    apply Continuous.intervalIntegrable
    unfold AffineDemand.price
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma assumption1_linearCost_p2 {n : ℕ} (c : ℝ) (hc : 0 ≤ c) :
    Assumption1 (fun _ : Fin n => linearCost c) := by
  intro _
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold linearCost
    exact ((LinearMap.mulLeft ℝ c).convexOn convex_univ).sup (convexOn_const 0 convex_univ)
  · intro x hx
    have heq : ∀ᶠ y in nhds x, linearCost c y = c * y := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      unfold linearCost
      exact max_eq_left (mul_nonneg hc (le_of_lt hy))
    exact ((differentiableAt_id.const_mul c).congr_of_eventuallyEq heq).differentiableWithinAt
  · intro x hx
    unfold linearCost
    exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc hx)
  · intro x
    unfold linearCost
    exact le_max_right _ _

private lemma nash_symmetric_eq {n m : ℕ} (D : AffineDemand m) (C : Fin n → ℝ → ℝ)
    (hC : Assumption1 C) (hsym : ∀ i i', C i = C i') (q : Fin n → Fin m → ℝ)
    (hq : IsNash D C Set.univ q) (i i' : Fin n) : q i = q i' := by
  let σ : Equiv.Perm (Fin n) := Equiv.swap i i'
  let qσ : Fin n → Fin m → ℝ := fun k => q (σ k)
  have hqσ : IsNash D C Set.univ qσ := by
    refine ⟨fun k j => ⟨(hq.1 (σ k) j).1, fun h => False.elim (h (Set.mem_univ _))⟩,
      fun k x hx => ?_⟩
    have hx' : x ∈ feasibleSupply Set.univ (σ k) :=
      fun j => ⟨(hx j).1, fun h => False.elim (h (Set.mem_univ _))⟩
    have hpay := hq.2 (σ k) x hx'
    have hdem_q : ∀ j, demand qσ j = demand q j := fun j =>
      Equiv.sum_comp σ (fun l => q l j)
    have hupd_eq : Function.update qσ k x = fun l => Function.update q (σ k) x (σ l) := by
      funext l
      by_cases hlk : l = k
      · subst hlk; simp [qσ]
      · have hne : σ l ≠ σ k := fun h => hlk (σ.injective h)
        simp [qσ, Function.update_of_ne hlk, Function.update_of_ne hne]
    have hdem_upd : ∀ j, demand (Function.update qσ k x) j = demand (Function.update q (σ k) x) j := by
      intro j
      rw [hupd_eq]
      exact Equiv.sum_comp σ (fun l => Function.update q (σ k) x l j)
    have hp1 : payoff D C (Function.update qσ k x) k = payoff D C (Function.update q (σ k) x) (σ k) := by
      unfold payoff supply
      simp only [Function.update_self, hdem_upd, hsym k (σ k)]
    have hp2 : payoff D C qσ k = payoff D C q (σ k) := by
      unfold payoff supply
      simp only [qσ, hdem_q, hsym k (σ k)]
    linarith
  have heq : qσ = q := by
    obtain ⟨⟨q₀, _, huniq⟩, _⟩ := lemma_1 D C hC Set.univ
    rw [huniq qσ hqσ, huniq q hq]
  have := congr_fun heq i
  simpa [qσ, σ] using this.symm

private lemma sym_linear_nash_and_welfare {n m : ℕ} (D : AffineDemand m) (hn : 1 ≤ n)
    (c : ℝ) (hc : 0 ≤ c) :
    let qsym : Fin n → Fin m → ℝ := fun _ j => max (D.α j - c) 0 / (((n : ℝ) + 1) * D.β j)
    IsNash D (fun _ => linearCost c) Set.univ qsym ∧
      socialWelfare D (fun _ => linearCost c) qsym =
        (((n : ℝ) + 1) ^ 2 - 1) / ((n : ℝ) + 1) ^ 2 *
          ∑ j, (max (D.α j - c) 0) ^ 2 / (2 * D.β j) := by
  intro qsym
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hfeas : qsym ∈ feasibleProfiles Set.univ := by
    intro i j
    refine ⟨div_nonneg (le_max_right _ _) (mul_nonneg (le_of_lt hn1) (le_of_lt (D.β_pos j))),
      fun h => False.elim (h (Set.mem_univ _))⟩
  have hdem : ∀ j, demand qsym j = (n : ℝ) * max (D.α j - c) 0 / (((n : ℝ) + 1) * D.β j) := by
    intro j
    unfold demand
    simp only [qsym, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  have hnash : IsNash D (fun _ => linearCost c) Set.univ qsym := by
    refine ⟨hfeas, fun i x hx => ?_⟩
    have hc1 : linearCost c (supply (Function.update qsym i x) i) = c * ∑ j, x j := by
      unfold linearCost supply
      simp only [Function.update_self]
      exact max_eq_left (mul_nonneg hc (Finset.sum_nonneg (fun j _ => (hx j).1)))
    have hc2 : linearCost c (supply qsym i) = c * ∑ j, qsym i j := by
      unfold linearCost supply
      exact max_eq_left (mul_nonneg hc (Finset.sum_nonneg (fun j _ => (hfeas i j).1)))
    unfold payoff
    dsimp only
    rw [hc1, hc2]
    have hdiff :
        ((∑ j, Function.update qsym i x i j * D.price j (demand (Function.update qsym i x) j)) -
            c * ∑ j, x j) -
          ((∑ j, qsym i j * D.price j (demand qsym j)) - c * ∑ j, qsym i j) =
        ∑ j, ((x j - qsym i j) * (D.α j - D.β j * demand qsym j - D.β j * qsym i j - c) -
          D.β j * (x j - qsym i j) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      have h1 : (∑ j, Function.update qsym i x i j * D.price j (demand (Function.update qsym i x) j)) -
          (∑ j, c * x j) =
          ∑ j, (x j * D.price j (demand (Function.update qsym i x) j) - c * x j) := by
        rw [← Finset.sum_sub_distrib]; simp only [Function.update_self]
      have h2 : (∑ j, qsym i j * D.price j (demand qsym j)) - (∑ j, c * qsym i j) =
          ∑ j, (qsym i j * D.price j (demand qsym j) - c * qsym i j) := by
        rw [← Finset.sum_sub_distrib]
      rw [h1, h2, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have hd : demand (Function.update qsym i x) j = demand qsym j + (x j - qsym i j) := by
        unfold demand
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase Finset.univ (fun k => qsym k j) (Finset.mem_univ i)]
        have hrest : ∑ k ∈ Finset.univ.erase i, Function.update qsym i x k j =
            ∑ k ∈ Finset.univ.erase i, qsym k j := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        rw [hrest, Function.update_self]
        ring
      rw [hd]
      unfold AffineDemand.price
      ring
    have hnonpos :
        ∑ j, ((x j - qsym i j) * (D.α j - D.β j * demand qsym j - D.β j * qsym i j - c) -
          D.β j * (x j - qsym i j) ^ 2) ≤ 0 := by
      apply Finset.sum_nonpos
      intro j _
      have hb : D.β j ≠ 0 := ne_of_gt (D.β_pos j)
      have hn1ne : (n : ℝ) + 1 ≠ 0 := ne_of_gt hn1
      have hterm1 : (x j - qsym i j) * (D.α j - D.β j * demand qsym j - D.β j * qsym i j - c) ≤ 0 := by
        rw [hdem j]
        dsimp only [qsym]
        by_cases hle : c ≤ D.α j
        · rw [max_eq_left (by linarith)]
          have hz : D.α j - D.β j * ((n : ℝ) * (D.α j - c) / (((n : ℝ) + 1) * D.β j)) -
              D.β j * ((D.α j - c) / (((n : ℝ) + 1) * D.β j)) - c = 0 := by
            field_simp; ring
          rw [hz, mul_zero]
        · push Not at hle
          rw [max_eq_right (by linarith)]
          simp only [mul_zero, zero_div, sub_zero]
          exact mul_nonpos_of_nonneg_of_nonpos (hx j).1 (by linarith)
      have hterm2 : 0 ≤ D.β j * (x j - qsym i j) ^ 2 :=
        mul_nonneg (le_of_lt (D.β_pos j)) (sq_nonneg _)
      linarith
    linarith
  refine ⟨hnash, ?_⟩
  unfold socialWelfare
  simp_rw [integral_price_p2]
  have hcost : ∑ i : Fin n, linearCost c (supply qsym i) =
      ∑ j, c * demand qsym j := by
    have h1 : ∀ i : Fin n, linearCost c (supply qsym i) = c * ∑ j, qsym i j := fun i =>
      max_eq_left (mul_nonneg hc (Finset.sum_nonneg (fun j _ => (hfeas i j).1)))
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum]
    rfl
  rw [hcost, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hdem j]
  have hb : D.β j ≠ 0 := ne_of_gt (D.β_pos j)
  have hn1ne : (n : ℝ) + 1 ≠ 0 := ne_of_gt hn1
  by_cases hle : c ≤ D.α j
  · rw [max_eq_left (by linarith)]
    field_simp
    ring
  · push Not at hle
    rw [max_eq_right (by linarith)]
    simp

theorem solution {n m : ℕ} (D : AffineDemand m) (hn : 1 ≤ n) :
    (∀ C : Fin n → ℝ → ℝ, Assumption1 C → (∀ i i', C i = C i') →
      ∀ q, IsNash D C Set.univ q →
        poa D C q ≤ ENNReal.ofReal (1 + 1 / (((n : ℝ) + 1) ^ 2 - 1))) ∧
    (1 ≤ m → ∃ C : Fin n → ℝ → ℝ, Assumption1 C ∧ (∀ i i', C i = C i') ∧
      (∃ q, IsNash D C Set.univ q) ∧
      ∀ q, IsNash D C Set.univ q →
        poa D C q = ENNReal.ofReal (1 + 1 / (((n : ℝ) + 1) ^ 2 - 1))) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden_pos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 - 1 := by nlinarith
  have hbound_ge1 : (1 : ℝ) ≤ 1 + 1 / (((n : ℝ) + 1) ^ 2 - 1) := by
    have : 0 ≤ 1 / (((n : ℝ) + 1) ^ 2 - 1) := div_nonneg zero_le_one (le_of_lt hden_pos)
    linarith
  have hratio : 1 / ((((n : ℝ) + 1) ^ 2 - 1) / ((n : ℝ) + 1) ^ 2) =
      1 + 1 / (((n : ℝ) + 1) ^ 2 - 1) := by
    have h1 : ((n : ℝ) + 1) ^ 2 - 1 ≠ 0 := ne_of_gt hden_pos
    have h2 : (n : ℝ) + 1 ≠ 0 := by linarith
    field_simp
    ring
  constructor
  · intro C hC hsym q hq
    obtain ⟨hCbar_assump, hq_bar, hpoa_le⟩ := lemma_2 D C hC q hq
    let i₀ : Fin n := ⟨0, hn⟩
    let c : ℝ := derivWithin (C i₀) (Set.Ici (supply q i₀)) (supply q i₀)
    have hCbar_eq : rightDerivLinearization C q = fun _ => linearCost c := by
      funext i
      unfold rightDerivLinearization
      have hqi : q i = q i₀ := nash_symmetric_eq D C hC hsym q hq i i₀
      have hsup : supply q i = supply q i₀ := by unfold supply; rw [hqi]
      rw [hsym i i₀, hsup]
    have hc_nonneg : 0 ≤ c := by
      by_contra hlt
      push Not at hlt
      have hzero : rightDerivLinearization C q i₀ (-1) = 0 :=
        (hCbar_assump i₀).2.2.1 (-1) (by norm_num)
      rw [hCbar_eq] at hzero
      dsimp only [linearCost] at hzero
      have hpos : 0 < c * (-1) := by linarith
      rw [max_eq_left (le_of_lt hpos)] at hzero
      linarith
    have hpoa1 : poa D C q ≤ poa D (fun _ => linearCost c) q := by
      have := hpoa_le q hq_bar
      rwa [hCbar_eq] at this
    have hq_lin : IsNash D (fun _ => linearCost c) Set.univ q := by
      rwa [hCbar_eq] at hq_bar
    obtain ⟨hqsym_nash, hsw_sym⟩ := sym_linear_nash_and_welfare D hn c hc_nonneg
    have hqq : q = fun _ j => max (D.α j - c) 0 / (((n : ℝ) + 1) * D.β j) := by
      obtain ⟨⟨q₀, _, huniq⟩, _⟩ := lemma_1 D (fun _ => linearCost c) (assumption1_linearCost_p2 c hc_nonneg) Set.univ
      rw [huniq q hq_lin, huniq _ hqsym_nash]
    have heff : efficientWelfare D (fun _ : Fin n => linearCost c) Set.univ =
        ∑ j, (max (D.α j - c) 0) ^ 2 / (2 * D.β j) := by
      have h := appendix_A3_efficient_welfare D hn (fun _ : Fin n => c) (fun _ => hc_nonneg)
      simpa [ciInf_const] using h
    set W := ∑ j, (max (D.α j - c) 0) ^ 2 / (2 * D.β j)
    have hW_nonneg : 0 ≤ W :=
      Finset.sum_nonneg (fun j _ => div_nonneg (sq_nonneg _) (by linarith [D.β_pos j]))
    have hpoa_val : poa D (fun _ => linearCost c) q ≤
        ENNReal.ofReal (1 + 1 / (((n : ℝ) + 1) ^ 2 - 1)) := by
      unfold poa
      rw [heff, hqq, hsw_sym]
      rcases eq_or_lt_of_le hW_nonneg with hW0 | hWpos
      · rw [← hW0, mul_zero, if_pos ⟨rfl, rfl⟩]
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hbound_ge1
      · have hfac_pos : 0 < (((n : ℝ) + 1) ^ 2 - 1) / ((n : ℝ) + 1) ^ 2 :=
          div_pos hden_pos (by positivity)
        have hsw_pos : 0 < (((n : ℝ) + 1) ^ 2 - 1) / ((n : ℝ) + 1) ^ 2 * W :=
          mul_pos hfac_pos hWpos
        rw [if_neg (by intro h; linarith [h.1])]
        rw [← ENNReal.ofReal_div_of_pos hsw_pos]
        have hdiv : W / ((((n : ℝ) + 1) ^ 2 - 1) / ((n : ℝ) + 1) ^ 2 * W) =
            1 + 1 / (((n : ℝ) + 1) ^ 2 - 1) := by
          have hWne : W ≠ 0 := ne_of_gt hWpos
          have h1 : ((n : ℝ) + 1) ^ 2 - 1 ≠ 0 := ne_of_gt hden_pos
          have h2 : (n : ℝ) + 1 ≠ 0 := by linarith
          field_simp
          ring
        rw [hdiv]
    exact le_trans hpoa1 hpoa_val
  · intro hm
    refine ⟨fun _ => linearCost 0, assumption1_linearCost_p2 0 (le_refl 0), fun _ _ => rfl, ?_, ?_⟩
    · obtain ⟨hqsym_nash, _⟩ := sym_linear_nash_and_welfare D hn 0 (le_refl 0)
      exact ⟨_, hqsym_nash⟩
    · intro q hq
      obtain ⟨hqsym_nash, hsw_sym⟩ := sym_linear_nash_and_welfare D hn 0 (le_refl 0)
      have hqq : q = fun _ j => max (D.α j - 0) 0 / (((n : ℝ) + 1) * D.β j) := by
        obtain ⟨⟨q₀, _, huniq⟩, _⟩ := lemma_1 D (fun _ => linearCost 0)
          (assumption1_linearCost_p2 0 (le_refl 0)) Set.univ
        rw [huniq q hq, huniq _ hqsym_nash]
      have heff : efficientWelfare D (fun _ : Fin n => linearCost 0) Set.univ =
          ∑ j, (max (D.α j - 0) 0) ^ 2 / (2 * D.β j) := by
        have h := appendix_A3_efficient_welfare D hn (fun _ : Fin n => (0 : ℝ)) (fun _ => le_refl 0)
        simpa [ciInf_const] using h
      set W := ∑ j, (max (D.α j - 0) 0) ^ 2 / (2 * D.β j)
      have hW_pos : 0 < W := by
        let j₀ : Fin m := ⟨0, hm⟩
        have hterm_pos : 0 < (max (D.α j₀ - 0) 0) ^ 2 / (2 * D.β j₀) := by
          rw [sub_zero, max_eq_left (le_of_lt (D.α_pos j₀))]
          exact div_pos (sq_pos_of_pos (D.α_pos j₀)) (by linarith [D.β_pos j₀])
        have hle : (max (D.α j₀ - 0) 0) ^ 2 / (2 * D.β j₀) ≤ W :=
          Finset.single_le_sum (f := fun j => (max (D.α j - 0) 0) ^ 2 / (2 * D.β j))
            (fun j _ => div_nonneg (sq_nonneg _) (by linarith [D.β_pos j]))
            (Finset.mem_univ j₀)
        linarith
      have hfac_pos : 0 < (((n : ℝ) + 1) ^ 2 - 1) / ((n : ℝ) + 1) ^ 2 :=
        div_pos hden_pos (by positivity)
      have hsw_pos : 0 < (((n : ℝ) + 1) ^ 2 - 1) / ((n : ℝ) + 1) ^ 2 * W :=
        mul_pos hfac_pos hW_pos
      unfold poa
      rw [heff, hqq, hsw_sym]
      rw [if_neg (by intro h; linarith [h.1])]
      rw [← ENNReal.ofReal_div_of_pos hsw_pos]
      have hdiv : W / ((((n : ℝ) + 1) ^ 2 - 1) / ((n : ℝ) + 1) ^ 2 * W) =
          1 + 1 / (((n : ℝ) + 1) ^ 2 - 1) := by
        have hWne : W ≠ 0 := ne_of_gt hW_pos
        have h1 : ((n : ℝ) + 1) ^ 2 - 1 ≠ 0 := ne_of_gt hden_pos
        have h2 : (n : ℝ) + 1 ≠ 0 := by linarith
        field_simp
        ring
      rw [hdiv]
