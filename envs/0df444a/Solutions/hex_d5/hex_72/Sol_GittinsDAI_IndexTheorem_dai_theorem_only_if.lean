-- Prove2me | solution 1 for GittinsDAI.IndexTheorem.dai_theorem_only_if
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:10:00.948346+00:00
-- url     : https://prove2.me/submissions/6e8798b1-2d51-4f4a-952c-7f83dea501c5

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Definitions.hex_a0.hex_b2.Def_GittinsIndex
import Definitions.hex_1e.hex_fc.Def_AllocationIndices_Index
import Definitions.hex_96.hex_e4.Def_GittinsPrevailingChargeValue
import Theorems.hex_c2.hex_fb.Thm_GittinsDAI_IndexTheorem_prevailing_charge_accounting_inactive
import Theorems.hex_8e.hex_bd.Thm_GittinsDAI_IndexTheorem_prevailing_charge_interleaving_gap
import Theorems.hex_1b.hex_91.Thm_BanditAlgorithm_gittins_finite_prevailing_charge_accounting
import Theorems.hex_5c.hex_69.Thm_BanditAlgorithm_summable_discounted_markovBanditRoundReward
import Theorems.hex_60.hex_4b.Thm_BanditAlgorithm_tendsto_gittins_terminal_retirement_potential_zero
import Theorems.hex_c2.hex_35.Thm_BanditAlgorithm_gittins_expected_terminal_potential_nonneg
import Theorems.hex_52.hex_a4.Thm_BanditAlgorithm_gittins_index_theorem
import Theorems.hex_c7.hex_fb.Thm_BanditAlgorithm_gittinsRetirementValue_eq_zero_iff_index_le

open MeasureTheory ProbabilityTheory BanditAlgorithm Filter Topology

namespace DAIOnlyIf

section ArgMax

variable {S : Type*} [MeasurableSpace S]

open Classical in
/-- The set of arms of maximal index. -/
noncomputable def maxArms {k : ℕ} (g : S → ℝ) (y : Fin k → S) : Finset (Fin k) :=
  Finset.univ.filter (fun i ↦ ∀ j, g (y j) ≤ g (y i))

lemma mem_maxArms {k : ℕ} (g : S → ℝ) (y : Fin k → S) (i : Fin k) :
    i ∈ maxArms g y ↔ ∀ j, g (y j) ≤ g (y i) := by
  classical
  simp [maxArms]

lemma maxArms_nonempty {k : ℕ} (hk : 0 < k) (g : S → ℝ) (y : Fin k → S) :
    (maxArms g y).Nonempty := by
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i ↦ g (y i))
    Finset.univ_nonempty
  exact ⟨i, (mem_maxArms g y i).2 fun j ↦ hi j (Finset.mem_univ j)⟩

/-- The smallest arm of maximal index. -/
noncomputable def argmaxArm {k : ℕ} (hk : 0 < k) (g : S → ℝ) (y : Fin k → S) : Fin k :=
  (maxArms g y).min' (maxArms_nonempty hk g y)

lemma argmaxArm_mem {k : ℕ} (hk : 0 < k) (g : S → ℝ) (y : Fin k → S) :
    ∀ j, g (y j) ≤ g (y (argmaxArm hk g y)) :=
  (mem_maxArms g y _).1 (Finset.min'_mem _ _)

lemma measurableSet_isMax {k : ℕ} {g : S → ℝ} (hg : Measurable g) (i : Fin k) :
    MeasurableSet {y : Fin k → S | ∀ j, g (y j) ≤ g (y i)} := by
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun j ↦
    measurableSet_le (hg.comp (measurable_pi_apply j)) (hg.comp (measurable_pi_apply i))

lemma measurable_argmaxArm {k : ℕ} (hk : 0 < k) {g : S → ℝ} (hg : Measurable g) :
    Measurable (argmaxArm (S := S) hk g) := by
  apply measurable_to_countable'
  intro i
  have hset : (argmaxArm hk g) ⁻¹' {i} =
      {y : Fin k → S | ∀ j, g (y j) ≤ g (y i)} ∩
        ⋂ j : Fin k, ({y : Fin k → S | ∀ l, g (y l) ≤ g (y j)}ᶜ ∪
          {_y : Fin k → S | i ≤ j}) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_setOf_eq,
      Set.mem_iInter, Set.mem_union, Set.mem_compl_iff]
    constructor
    · intro hy
      subst hy
      refine ⟨argmaxArm_mem hk g y, fun j ↦ ?_⟩
      by_cases hj : ∀ l, g (y l) ≤ g (y j)
      · exact Or.inr (Finset.min'_le _ _ ((mem_maxArms g y j).2 hj))
      · exact Or.inl hj
    · rintro ⟨hi, hmin⟩
      apply le_antisymm
      · exact Finset.min'_le _ _ ((mem_maxArms g y i).2 hi)
      · apply Finset.le_min'
        intro j hj
        rcases hmin j with h | h
        · exact absurd ((mem_maxArms g y j).1 hj) h
        · exact h
  rw [hset]
  exact (measurableSet_isMax hg i).inter (MeasurableSet.iInter fun j ↦
    (measurableSet_isMax hg j).compl.union (MeasurableSet.const _))

/-- A deterministic index policy: always continue the smallest arm of maximal index. -/
noncomputable def indexPolicy {k : ℕ} (hk : 0 < k) {g : S → ℝ} (hg : Measurable g) :
    MarkovBanditPolicy k S where
  select n := Kernel.deterministic (fun h : MarkovBanditHistory k S n ↦ argmaxArm hk g h.2)
    ((measurable_argmaxArm hk hg).comp measurable_snd)
  markov n := inferInstance

end ArgMax

lemma retirementValue_nonneg {S : Type*} [MeasurableSpace S] (P : Kernel S S) [IsMarkovKernel P]
    (r : S → ℝ) (α γ : ℝ) (y : S) : 0 ≤ gittinsRetirementValue P r α γ y := by
  unfold gittinsRetirementValue
  by_cases hb : BddAbove (insert (0 : ℝ) {v : ℝ | ∃ τ : (ℕ → S) → ℕ∞,
      IsTrajStoppingTime τ ∧ (∀ ω, 1 ≤ τ ω) ∧
      v = ∫ ω, discountedStoppedSum α (fun y ↦ r y - γ) τ ω ∂markovChainMeasure P y})
  · exact le_csSup hb (Set.mem_insert 0 _)
  · rw [Real.sSup_of_not_bddAbove hb]

lemma prevailing_le_current {k : ℕ} {S : Type*} (g : S → ℝ) :
    ∀ (n : ℕ) (h : MarkovBanditHistory k S n) (i : Fin k),
      currentHistoryPrevailingCharge g n h i ≤ g (h.2 i)
  | 0, h, i => le_rfl
  | n + 1, h, i => by
      rw [currentHistoryPrevailingCharge]
      exact min_le_right _ _

end DAIOnlyIf

open DAIOnlyIf GittinsDAI.IndexTheorem in
theorem solution {k : ℕ} {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    (P : Kernel S S) [IsMarkovKernel P] {r : S → ℝ} (hr : Measurable r) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hint : DiscountedRewardIntegrable P r α)
    (hg : Measurable (gittinsIndex P r α))
    (π : MarkovBanditPolicy k S) (x : Fin k → S)
    (hopt : markovBanditDiscountedValue P r α π x =
        ⨆ π' : MarkovBanditPolicy k S, markovBanditDiscountedValue P r α π' x) :
    ∀ n : ℕ, ∀ᵐ h ∂(markovBanditMeasure P π x n),
        (π.select n) h {a | ∀ j, gittinsIndex P r α (h.2 j) ≤ gittinsIndex P r α (h.2 a)} = 1 := by
  -- there is at least one arm
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0
      exfalso
      have h1 := measure_univ (μ := (π.select 0) (fun t ↦ t.elim0, x))
      rw [Set.univ_eq_empty_iff.2 (inferInstance : IsEmpty (Fin 0)), measure_empty] at h1
      exact zero_ne_one h1
    · exact hk0
  set ν := gittinsIndex P r α with hν
  let πs : MarkovBanditPolicy k S := indexPolicy hk hg
  have hπs : IsGittinsIndexPolicy P r α πs := by
    intro n h
    change (Kernel.deterministic (fun h' : MarkovBanditHistory k S n ↦ argmaxArm hk ν h'.2)
      ((measurable_argmaxArm hk hg).comp measurable_snd)) h _ = 1
    rw [Kernel.deterministic_apply]
    exact Measure.dirac_apply_of_mem (argmaxArm_mem hk ν h.2)
  -- the optimal value
  have hVstar : markovBanditDiscountedValue P r α πs x =
      ⨆ π' : MarkovBanditPolicy k S, markovBanditDiscountedValue P r α π' x :=
    gittins_index_theorem P hr hα0 hα1 hint πs hπs x
  have hVeq : markovBanditDiscountedValue P r α π x =
      markovBanditDiscountedValue P r α πs x := hopt.trans hVstar.symm
  -- partial sums converge
  have hlimπ : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, α ^ n * markovBanditRoundReward P r π x n)
      atTop (𝓝 (markovBanditDiscountedValue P r α π x)) :=
    (summable_discounted_markovBanditRoundReward P hr hα0 hα1 hint π x).hasSum.tendsto_sum_nat
  have hlimπs : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, α ^ n * markovBanditRoundReward P r πs x n +
      α ^ N * markovBanditExpectedRetirementPotential P r α πs x N)
      atTop (𝓝 (markovBanditDiscountedValue P r α πs x + 0)) :=
    (summable_discounted_markovBanditRoundReward P hr hα0 hα1 hint πs x).hasSum.tendsto_sum_nat.add
      (tendsto_gittins_terminal_retirement_potential_zero P hr hα0 hα1 hint πs x)
  -- abbreviations
  let μK : (n : ℕ) → Measure (MarkovBanditHistory k S n × (Fin k × S)) := fun n ↦
    (markovBanditMeasure P π x n).compProd (markovBanditStepKernel P π n)
  let Inact : (n : ℕ) → MarkovBanditHistory k S n × (Fin k × S) → ℝ := fun n p ↦
    ∑ i ∈ Finset.univ.erase p.2.1,
      gittinsRetirementValue P r α (currentHistoryPrevailingCharge ν n p.1 i) (p.1.2 i)
  let Gap : (n : ℕ) → Fin k → MarkovBanditHistory k S n × (Fin k × S) → ℝ := fun n i p ↦
    max 0 (currentHistoryPrevailingCharge ν n p.1 i - currentHistoryPrevailingCharge ν n p.1 p.2.1)
  have hInact_nonneg : ∀ n p, 0 ≤ Inact n p := fun n p ↦
    Finset.sum_nonneg fun i _ ↦ retirementValue_nonneg P r α _ _
  have hGap_nonneg : ∀ n i p, 0 ≤ Gap n i p := fun n i p ↦ le_max_left _ _
  have hInact_int : ∀ n, Integrable (Inact n) (μK n) :=
    (prevailing_charge_accounting_inactive P hr hα0 hα1 hint π x 0).1
  -- the key inequality
  have hkey : ∀ (n0 m : ℕ) (i : Fin k),
      (1 - α) * (α ^ n0 * ∫ p, Inact n0 p ∂μK n0) +
        α ^ m * (1 - α) * ∫ p, Gap m i p ∂μK m ≤ 0 := by
    intro n0 m i
    set c := (1 - α) * (α ^ n0 * ∫ p, Inact n0 p ∂μK n0) +
        α ^ m * (1 - α) * ∫ p, Gap m i p ∂μK m with hc
    have hle : markovBanditDiscountedValue P r α π x + c ≤
        markovBanditDiscountedValue P r α πs x + 0 := by
      refine le_of_tendsto_of_tendsto (hlimπ.add_const c) hlimπs ?_
      filter_upwards [eventually_gt_atTop (max n0 m)] with N hN
      have hn0N : n0 < N := lt_of_le_of_lt (le_max_left _ _) hN
      have hmN : m < N := lt_of_le_of_lt (le_max_right _ _) hN
      obtain ⟨-, hC1⟩ := prevailing_charge_accounting_inactive P hr hα0 hα1 hint π x N
      obtain ⟨-, hC2⟩ := prevailing_charge_interleaving_gap P hr hα0 hα1 hint π πs hπs x hmN i
      obtain ⟨-, hacc⟩ := gittins_finite_prevailing_charge_accounting P hr hα0 hα1 hint π πs hπs x N
      have hT := gittins_expected_terminal_potential_nonneg P hr hα0 hα1 hint π x N
      have hsingle : α ^ n0 * ∫ p, Inact n0 p ∂μK n0 ≤
          ∑ n ∈ Finset.range N, α ^ n * ∫ p, Inact n p ∂μK n := by
        refine Finset.single_le_sum (f := fun n ↦ α ^ n * ∫ p, Inact n p ∂μK n)
          (fun n _ ↦ mul_nonneg (pow_nonneg hα0.le _)
            (integral_nonneg fun p ↦ hInact_nonneg n p)) (Finset.mem_range.2 hn0N)
      have h1α : 0 ≤ 1 - α := by linarith
      have hαN : 0 ≤ α ^ N * markovBanditExpectedRetirementPotential P r α π x N :=
        mul_nonneg (pow_nonneg hα0.le _) hT
      change (∑ n ∈ Finset.range N, α ^ n * markovBanditRoundReward P r π x n) + c ≤
        (∑ n ∈ Finset.range N, α ^ n * markovBanditRoundReward P r πs x n) +
          α ^ N * markovBanditExpectedRetirementPotential P r α πs x N
      have hmul := mul_le_mul_of_nonneg_left hsingle h1α
      rw [hc]
      linarith
    rw [hVeq] at hle
    linarith
  have hInact_zero : ∀ n, ∫ p, Inact n p ∂μK n = 0 := by
    intro n
    have h := hkey n 0 ⟨0, hk⟩
    have h1 : 0 ≤ ∫ p, Inact n p ∂μK n := integral_nonneg fun p ↦ hInact_nonneg n p
    have h2 : 0 ≤ ∫ p, Gap 0 ⟨0, hk⟩ p ∂μK 0 := integral_nonneg fun p ↦ hGap_nonneg 0 _ p
    have h1α : 0 < 1 - α := by linarith
    have hpow : 0 < α ^ n := pow_pos hα0 n
    have h3 : 0 ≤ α ^ 0 * (1 - α) * ∫ p, Gap 0 ⟨0, hk⟩ p ∂μK 0 :=
      mul_nonneg (mul_nonneg (pow_nonneg hα0.le _) h1α.le) h2
    have h4 : (1 - α) * (α ^ n * ∫ p, Inact n p ∂μK n) ≤ 0 := by linarith
    have h5 : 0 ≤ (1 - α) * (α ^ n * ∫ p, Inact n p ∂μK n) :=
      mul_nonneg h1α.le (mul_nonneg hpow.le h1)
    have h6 : (1 - α) * (α ^ n * ∫ p, Inact n p ∂μK n) = 0 := le_antisymm h4 h5
    rcases mul_eq_zero.1 h6 with h7 | h7
    · linarith
    · rcases mul_eq_zero.1 h7 with h8 | h8
      · exact absurd h8 hpow.ne'
      · exact h8
  have hGap_zero : ∀ m i, ∫ p, Gap m i p ∂μK m = 0 := by
    intro m i
    have h := hkey 0 m i
    have h1 : 0 ≤ ∫ p, Inact 0 p ∂μK 0 := integral_nonneg fun p ↦ hInact_nonneg 0 p
    have h2 : 0 ≤ ∫ p, Gap m i p ∂μK m := integral_nonneg fun p ↦ hGap_nonneg m i p
    have h1α : 0 < 1 - α := by linarith
    have hpow : 0 < α ^ m := pow_pos hα0 m
    have h3 : 0 ≤ (1 - α) * (α ^ 0 * ∫ p, Inact 0 p ∂μK 0) :=
      mul_nonneg h1α.le (mul_nonneg (pow_nonneg hα0.le _) h1)
    have h4 : α ^ m * (1 - α) * ∫ p, Gap m i p ∂μK m ≤ 0 := by linarith
    have h5 : 0 < α ^ m * (1 - α) := mul_pos hpow h1α
    nlinarith
  intro n
  -- almost every (history, choice) pair selects a maximal-index arm
  have haeInact : Inact n =ᵐ[μK n] 0 :=
    (integral_eq_zero_iff_of_nonneg (hInact_nonneg n) (hInact_int n)).1 (hInact_zero n)
  have haeGap : ∀ i, Gap n i =ᵐ[μK n] 0 := fun i ↦
    (integral_eq_zero_iff_of_nonneg (hGap_nonneg n i)
      (prevailing_charge_interleaving_gap P hr hα0 hα1 hint π πs hπs x
        (Nat.lt_succ_self n) i).1).1 (hGap_zero n i)
  have haeB : ∀ᵐ p ∂μK n, ∀ j, ν (p.1.2 j) ≤ ν (p.1.2 p.2.1) := by
    filter_upwards [haeInact, ae_all_iff.2 haeGap] with p hp hgap j
    by_cases hja : j = p.2.1
    · rw [hja]
    have hGj : gittinsRetirementValue P r α (currentHistoryPrevailingCharge ν n p.1 j)
        (p.1.2 j) = 0 := by
      have hsum : Inact n p = 0 := hp
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
        retirementValue_nonneg P r α (currentHistoryPrevailingCharge ν n p.1 i) (p.1.2 i))).1 hsum
      exact this j (Finset.mem_erase.2 ⟨hja, Finset.mem_univ j⟩)
    have hνj : ν (p.1.2 j) ≤ currentHistoryPrevailingCharge ν n p.1 j :=
      (gittinsRetirementValue_eq_zero_iff_index_le P hr hα0 hα1 hint _ _).1 hGj
    have hgj : Gap n j p = 0 := hgap j
    have hlam : currentHistoryPrevailingCharge ν n p.1 j ≤
        currentHistoryPrevailingCharge ν n p.1 p.2.1 := by
      have : max 0 (currentHistoryPrevailingCharge ν n p.1 j -
          currentHistoryPrevailingCharge ν n p.1 p.2.1) = 0 := hgj
      have h' := le_max_right 0 (currentHistoryPrevailingCharge ν n p.1 j -
          currentHistoryPrevailingCharge ν n p.1 p.2.1)
      linarith
    have hcur := prevailing_le_current ν n p.1 p.2.1
    linarith
  have hae2 := Measure.ae_ae_of_ae_compProd haeB
  filter_upwards [hae2] with h hh
  have hsel : ∀ᵐ a ∂(π.select n) h, ∀ j, ν (h.2 j) ≤ ν (h.2 a) := by
    have hh' : ∀ᵐ q ∂((π.select n).compProd
        (P.comap (fun p ↦ p.1.2 p.2) measurable_currentArmState)) h,
        ∀ j, ν (h.2 j) ≤ ν (h.2 q.1) := hh
    have h3 := Kernel.ae_ae_of_ae_compProd hh'
    filter_upwards [h3] with a ha
    obtain ⟨_, hc⟩ := ha.exists
    exact hc
  have hmeasA : MeasurableSet {a : Fin k | ∀ j, ν (h.2 j) ≤ ν (h.2 a)} :=
    (Set.toFinite _).measurableSet
  rw [← prob_compl_eq_zero_iff hmeasA]
  rw [ae_iff] at hsel
  exact hsel
