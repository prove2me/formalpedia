-- Prove2me | solution 1 for ParallelDiffusionLB.NearIsotropic.lemma_A_10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:13:16.020537+00:00
-- url     : https://prove2.me/submissions/f321d2f6-abbb-426a-a799-a0f99385146b

import Theorems.hex_c7.hex_e6.Thm_ParallelDiffusionLB_NearIsotropic_lemma_A_5
import Theorems.hex_9a.hex_e6.Thm_ParallelDiffusionLB_NearIsotropic_lemma_A_6
import Theorems.hex_bb.hex_84.Thm_ParallelDiffusionLB_NearIsotropic_lemma_A_4_tails
import Theorems.hex_9d.hex_c1.Thm_ParallelDiffusionLB_NearIsotropic_infra_logLikelihood_coord

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section
open ParallelDiffusionLB.NearIsotropic

private lemma F12_unif_apply {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (T : Finset α) (A : Set α) [DecidablePred (· ∈ A)] :
    uniformFinset T A = (T.card : ℝ≥0∞)⁻¹ * ((T.filter (· ∈ A)).card : ℝ≥0∞) := by
  unfold uniformFinset
  simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, Measure.dirac_apply,
    smul_eq_mul, Set.indicator_apply, Pi.one_apply]
  rw [Finset.sum_boole]

private lemma F12_unif_lintegral {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (T : Finset α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(uniformFinset T) = (T.card : ℝ≥0∞)⁻¹ * ∑ x ∈ T, f x := by
  unfold uniformFinset
  rw [lintegral_smul_measure, lintegral_finsetSum_measure]
  simp [lintegral_dirac]

private lemma F12_card_univ (m : ℕ) : (Finset.univ : Finset (Cube m)).card = 2 ^ m := by
  simp [Finset.card_univ]

private lemma F12_isProb (m n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 2 ^ m) :
    IsProbabilityMeasure (codebookLaw m n) := by
  constructor
  classical
  unfold codebookLaw
  rw [F12_unif_apply, Finset.filter_true_of_mem (fun _ _ => Set.mem_univ _)]
  have hpos : ((Finset.univ : Finset (Cube m)).powersetCard n).card ≠ 0 := by
    rw [Finset.card_powersetCard, F12_card_univ]
    exact (Nat.choose_pos h2).ne'
  apply ENNReal.inv_mul_cancel
  · exact_mod_cast hpos
  · exact ENNReal.natCast_ne_top _

private lemma F12_sparse (m n : ℕ) (hn : 1 ≤ n) (hnm : n ≤ 2 ^ m) (τ : ℝ) (hτ : 0 < τ)
    (B : ℕ) (ε ρ : ℝ) (x : E m) :
    (codebookLaw m n).real {S | 0 < gate B ε ρ S τ x} ≤
      n * Real.exp (1 - cutoff m B ε ρ τ) := by
  classical
  set t := cutoff m B ε ρ τ
  set T := (Finset.univ : Finset (Cube m)).powersetCard n
  set A0 := (Finset.univ : Finset (Cube m)).filter (fun y => t - 1 < logLikelihood τ y x)
  set M := 2 ^ m
  have hM : (Finset.univ : Finset (Cube m)).card = M := F12_card_univ m
  have hsub : T.filter (· ∈ {S | 0 < gate B ε ρ S τ x}) ⊆
      A0.biUnion (fun y => T.filter (y ∈ ·)) := by
    intro S hS
    rw [Finset.mem_filter] at hS
    obtain ⟨hST, hg⟩ := hS
    have hcard : S.card = n := (Finset.mem_powersetCard.1 hST).2
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    have hv : 0 < 1 + evidence S τ x - t := by
      by_contra h
      push Not at h
      simp only [Set.mem_ofPred_eq, gate] at hg
      rw [max_eq_left h] at hg
      simp at hg
    have hfin : ((fun y => logLikelihood τ y x) '' (S : Set (Cube m))).Finite :=
      (S.finite_toSet).image _
    have hnei : ((fun y => logLikelihood τ y x) '' (S : Set (Cube m))).Nonempty := by
      obtain ⟨y, hy⟩ := hne; exact ⟨_, Set.mem_image_of_mem _ (Finset.mem_coe.2 hy)⟩
    obtain ⟨y, hyS, hyv⟩ := hnei.csSup_mem hfin
    have hev : evidence S τ x = logLikelihood τ y x := by unfold evidence; exact hyv.symm
    rw [Finset.mem_biUnion]
    refine ⟨y, ?_, Finset.mem_filter.2 ⟨hST, hyS⟩⟩
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    rw [← hev]; linarith
  have hcnt : ∀ y, (T.filter (y ∈ ·)).card = Nat.choose (M - 1) (n - 1) := by
    intro y
    have := Finset.card_filter_powersetCard_subset {y} (Finset.univ : Finset (Cube m)) n
      (Finset.subset_univ _) (by simp; omega)
    rw [hM, Finset.card_singleton] at this
    rw [← this]; congr 1
    exact Finset.filter_congr (fun S _ => by simp)
  have hle : (T.filter (· ∈ {S | 0 < gate B ε ρ S τ x})).card ≤
      A0.card * Nat.choose (M - 1) (n - 1) := by
    refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
    rw [Finset.sum_congr rfl (fun y _ => hcnt y)]; simp
  -- choose identity
  have hM1 : 1 ≤ M := Nat.one_le_two_pow
  have hchoose : M * Nat.choose (M - 1) (n - 1) = Nat.choose M n * n := by
    have := Nat.add_one_mul_choose_eq (M - 1) (n - 1)
    rwa [Nat.sub_add_cancel hM1, Nat.sub_add_cancel hn] at this
  have hTcard : T.card = Nat.choose M n := by rw [Finset.card_powersetCard, hM]
  have hTpos : 0 < Nat.choose M n := Nat.choose_pos hnm
  -- Markov count
  have hA0 : (A0.card : ℝ) * Real.exp (t - 1) ≤ M := by
    have hcoord := infra_logLikelihood_coord m τ hτ
    have hsum := hcoord.2.1 x
    have h1 : (A0.card : ℝ) * Real.exp (t - 1) ≤ ∑ y ∈ A0, likelihood τ y x := by
      rw [← nsmul_eq_mul]
      apply Finset.card_nsmul_le_sum
      intro y hy
      have hy' := (Finset.mem_filter.1 hy).2
      have hpos := (hcoord.1 y x).1
      have : likelihood τ y x = Real.exp (logLikelihood τ y x) := by
        unfold logLikelihood; rw [Real.exp_log hpos]
      rw [this]; exact Real.exp_le_exp.2 hy'.le
    have h2 : ∑ y ∈ A0, likelihood τ y x ≤ ∑ y, likelihood τ y x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun y _ _ => (hcoord.1 y x).1.le)
    rw [hsum] at h2
    have : ((2:ℝ) ^ m) = (M : ℝ) := by simp [M]
    linarith
  -- assemble
  have hcb : codebookLaw m n = uniformFinset T := rfl
  rw [hcb, measureReal_def, F12_unif_apply, ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp only [ENNReal.toReal_natCast]
  have hTposR : (0:ℝ) < T.card := by rw [hTcard]; exact_mod_cast hTpos
  rw [inv_mul_le_iff₀ hTposR]
  have hleR : ((T.filter (· ∈ {S | 0 < gate B ε ρ S τ x})).card : ℝ) ≤
      (A0.card : ℝ) * (Nat.choose (M - 1) (n - 1) : ℝ) := by exact_mod_cast hle
  have hchR : (M : ℝ) * (Nat.choose (M - 1) (n - 1) : ℝ) = (T.card : ℝ) * n := by
    rw [hTcard]; exact_mod_cast hchoose
  have hMpos : (0:ℝ) < M := by positivity
  have hexp : Real.exp (1 - t) * Real.exp (t - 1) = 1 := by rw [← Real.exp_add]; simp
  -- A0 * C ≤ T * n * exp(1-t)
  have : (A0.card : ℝ) * (Nat.choose (M - 1) (n - 1) : ℝ) ≤ T.card * (n * Real.exp (1 - t)) := by
    have hC0 : (0:ℝ) ≤ Nat.choose (M - 1) (n - 1) := by positivity
    have key : (A0.card : ℝ) * (Nat.choose (M - 1) (n - 1) : ℝ) * M ≤
        T.card * (n * Real.exp (1 - t)) * M := by
      calc (A0.card : ℝ) * (Nat.choose (M - 1) (n - 1) : ℝ) * M
          = (A0.card * Real.exp (t - 1)) * (Real.exp (1 - t) * (M * Nat.choose (M - 1) (n - 1))) := by
            rw [show (A0.card : ℝ) * Real.exp (t - 1) * (Real.exp (1 - t) * (M * Nat.choose (M - 1) (n - 1)))
              = A0.card * (Real.exp (1 - t) * Real.exp (t - 1)) * (Nat.choose (M - 1) (n - 1)) * M by ring,
              hexp]; ring
        _ ≤ M * (Real.exp (1 - t) * (M * Nat.choose (M - 1) (n - 1))) := by
            gcongr
        _ = T.card * (n * Real.exp (1 - t)) * M := by rw [hchR]; ring
    exact le_of_mul_le_mul_right key hMpos
  linarith

private lemma F12_prod_le (m : ℕ) (ν : Measure (E m)) [IsProbabilityMeasure ν]
    (A : Set (Cube m × E m)) (c : ℝ≥0∞) (h : ∀ y, ν (Prod.mk y ⁻¹' A) ≤ c) :
    ((uniformFinset (Finset.univ : Finset (Cube m))).prod ν) A ≤ c := by
  classical
  have hsub : A ⊆ ⋃ y ∈ (Finset.univ : Finset (Cube m)),
      ({y} : Set (Cube m)) ×ˢ toMeasurable ν (Prod.mk y ⁻¹' A) := by
    intro p hp
    simp only [Set.mem_iUnion]
    exact ⟨p.1, Finset.mem_univ _, ⟨rfl, subset_toMeasurable _ _ (by simpa using hp)⟩⟩
  have hcard : ((Finset.univ : Finset (Cube m)).card : ℝ≥0∞) ≠ 0 := by
    rw [F12_card_univ]; exact_mod_cast (Nat.two_pow_pos m).ne'
  calc ((uniformFinset (Finset.univ : Finset (Cube m))).prod ν) A
      ≤ _ := measure_mono hsub
    _ ≤ ∑ y ∈ (Finset.univ : Finset (Cube m)),
          ((uniformFinset (Finset.univ : Finset (Cube m))).prod ν)
            (({y} : Set (Cube m)) ×ˢ toMeasurable ν (Prod.mk y ⁻¹' A)) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ y ∈ (Finset.univ : Finset (Cube m)),
          ((Finset.univ : Finset (Cube m)).card : ℝ≥0∞)⁻¹ * c := by
        apply Finset.sum_le_sum
        intro y _
        rw [Measure.prod_prod, measure_toMeasurable, F12_unif_apply]
        have : ((Finset.univ : Finset (Cube m)).filter (· ∈ ({y} : Set (Cube m)))).card = 1 := by
          rw [Finset.card_eq_one]; exact ⟨y, by ext z; simp⟩
        rw [this, Nat.cast_one, mul_one]
        exact mul_le_mul_right (h y) _
    _ = c := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hcard
          (ENNReal.natCast_ne_top _), one_mul]

theorem solution (d m B P n : ℕ) (hm : 2 ≤ m) (hB : 1 ≤ B) (hP : 1 ≤ P)
    (hn : 1 ≤ n) (hnm : n ≤ 2 ^ m) (γ ε ρ H τ : ℝ)
    (hγ : 0 < γ) (hmg : Real.sqrt 2 * γ ≤ m) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/10) (hd : m ≤ d) (hBd : B ≤ d)
    (hH : LargeH d m B P γ ε ρ H) (hτ : γ ≤ τ) :
    (rate m n ≤ lowerRate d m B P ε ρ τ → ∀ x,
      (codebookLaw m n).real {S | 0 < gate B ε ρ S τ x} ≤ hidingBudget d P ρ) ∧
    (upperRate m γ H τ ≤ rate m n →
      1 - hidingBudget d P ρ ≤
        (codebookLaw m n).real {S | localAnswer B ε S τ = nullScore m τ}) := by
  classical
  have hmR : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hτ0 : 0 < τ := by linarith
  have hdR : (2:ℝ) ≤ d := by exact_mod_cast (le_trans hm hd)
  have hPR : (1:ℝ) ≤ P := by exact_mod_cast hP
  have hBR : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  set δ := hidingBudget d P ρ with hδdef
  have hδ0 : 0 < δ := by rw [hδdef]; unfold hidingBudget; positivity
  refine ⟨fun hrate x => ?_, fun hrate => ?_⟩
  · refine le_trans (F12_sparse m n hn hnm τ hτ0 B ε ρ x) ?_
    set t := cutoff m B ε ρ τ
    unfold rate lowerRate at hrate
    rw [div_le_div_iff_of_pos_right hm0] at hrate
    have hL : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
    rw [← hδdef, hL] at hrate
    have hn' : (n:ℝ) ≤ Real.exp (t - 1) * δ := by
      calc (n:ℝ) = Real.exp (Real.log n) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (t + Real.log δ - 1) := Real.exp_le_exp.2 (by linarith)
        _ = Real.exp (t - 1) * δ := by
          rw [show t + Real.log δ - 1 = (t - 1) + Real.log δ by ring, Real.exp_add,
            Real.exp_log hδ0]
    have : Real.exp (1 - t) * Real.exp (t - 1) = 1 := by rw [← Real.exp_add]; simp
    calc (n:ℝ) * Real.exp (1 - t) ≤ Real.exp (t - 1) * δ * Real.exp (1 - t) :=
          mul_le_mul_of_nonneg_right hn' (Real.exp_pos _).le
      _ = δ := by rw [mul_comm (Real.exp (t-1)) δ, mul_assoc, mul_comm (Real.exp (t-1)), this, mul_one]
  · have := F12_isProb m n hn hnm
    obtain ⟨hH1, hHδ, hHζ, hH4⟩ := hH
    set τ' := nearbyNoise m γ τ with hτ'def
    have hτ'0 : 0 < τ' := by
      rw [hτ'def]; unfold nearbyNoise
      have h2 : 2 * γ ^ 2 ≤ (m:ℝ) ^ 2 := by
        have h := mul_le_mul hmg hmg (by positivity) (by linarith)
        have : Real.sqrt 2 * γ * (Real.sqrt 2 * γ) = 2 * γ ^ 2 := by
          have := Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num); nlinarith
        nlinarith
      have : γ ^ 2 / (m:ℝ) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
      exact mul_pos hτ0 (Real.sqrt_pos.2 (by linarith))
    set α' := informationLevel m τ'
    set Lg := Real.log (1 + (2:ℝ) ^ m)
    have hLg : 1 ≤ Lg := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have h4 : (4:ℝ) ≤ 2 ^ m := by
        calc (4:ℝ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
      have := Real.exp_one_lt_d9
      linarith
    -- rate condition
    have hgap : Real.sqrt (8 * H * m) / τ' ≤ Real.log n - H - m * α' := by
      unfold upperRate rate at hrate
      rw [← hτ'def] at hrate
      have hmul := mul_le_mul_of_nonneg_left hrate hm0.le
      have e1 : (m:ℝ) * (Real.log n / m) = Real.log n := by field_simp
      have e2 : (m:ℝ) * (α' + H / m + Real.sqrt (8 * H / m) / τ') =
          m * α' + H + Real.sqrt (8 * H * m) / τ' := by
        have : (m:ℝ) * Real.sqrt (8 * H / m) = Real.sqrt (8 * H * m) := by
          rw [show (8:ℝ) * H * m = (8 * H / m) * m ^ 2 by field_simp,
            Real.sqrt_mul (by positivity), Real.sqrt_sq hm0.le]; ring
        rw [← this]; field_simp
      rw [e1, e2] at hmul; linarith
    -- tail bound
    have htails := (lemma_A_4_tails m (by omega)) τ' hτ'0
    have hPset : ((uniformFinset (Finset.univ : Finset (Cube m))).prod (stdGaussian (E m)))
        {yz | Real.log n - H ≤ logLikelihood τ' yz.1 (vertex yz.1 + τ' • yz.2)} ≤
        ENNReal.ofReal (Real.exp (-H)) := by
      apply F12_prod_le
      intro y
      set t0 := Real.sqrt (8 * H * m) / τ'
      have ht0 : 0 ≤ t0 := by positivity
      have hb := htails.2.2 y 1 (Or.inl rfl) t0 ht0
      have hexp : -(τ' ^ 2 * t0 ^ 2) / (8 * m) = -H := by
        have : t0 ^ 2 = 8 * H * m / τ' ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by positivity)]
        rw [this]; field_simp
      rw [hexp] at hb
      calc (stdGaussian (E m)) (Prod.mk y ⁻¹'
            {yz | Real.log n - H ≤ logLikelihood τ' yz.1 (vertex yz.1 + τ' • yz.2)})
          ≤ (stdGaussian (E m)) {z | t0 ≤ 1 * (logLikelihood τ' y (vertex y + τ' • z) - m * α')} := by
            apply measure_mono
            intro z hz
            simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hz ⊢
            linarith
        _ = ENNReal.ofReal ((stdGaussian (E m)).real
              {z | t0 ≤ 1 * (logLikelihood τ' y (vertex y + τ' • z) - m * α')}) :=
            (ofReal_measureReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal (Real.exp (-H)) := ENNReal.ofReal_le_ofReal hb
    -- KL bound
    have h6 := lemma_A_6 m n (by omega) hn hnm τ' H hτ'0 (by linarith)
    have hKL : (∫⁻ S, InformationTheory.klDiv (blockLaw S τ') (nullLaw m τ') ∂(codebookLaw m n)) ≤
        ENNReal.ofReal (Real.exp (-H) + Lg * Real.exp (-H)) := by
      refine le_trans h6.1 (le_trans h6.2 ?_)
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity)]
      gcongr
    -- Fisher bound
    set c5 := 2 * Real.exp 1 * (m : ℝ) ^ 2 / (γ ^ 2 * τ ^ 2)
    have hF : (∫⁻ S, fisherError S τ ∂(codebookLaw m n)) ≤
        ENNReal.ofReal (c5 * (Real.exp (-H) + Lg * Real.exp (-H))) := by
      have hcb : codebookLaw m n = uniformFinset ((Finset.univ : Finset (Cube m)).powersetCard n) :=
        rfl
      calc (∫⁻ S, fisherError S τ ∂(codebookLaw m n))
          ≤ ∫⁻ S, ENNReal.ofReal c5 * InformationTheory.klDiv (blockLaw S τ') (nullLaw m τ')
              ∂(codebookLaw m n) := by
            rw [hcb, F12_unif_lintegral, F12_unif_lintegral]
            gcongr with S hS
            have hcard := (Finset.mem_powersetCard.1 hS).2
            exact lemma_A_5 m γ hγ hm hmg S (Finset.card_pos.1 (by omega)) τ hτ
        _ = ENNReal.ofReal c5 * ∫⁻ S, InformationTheory.klDiv (blockLaw S τ') (nullLaw m τ')
              ∂(codebookLaw m n) := by
            rw [hcb, F12_unif_lintegral, F12_unif_lintegral, Finset.mul_sum, Finset.mul_sum,
              Finset.mul_sum]
            congr 1; ext S; ring
        _ ≤ ENNReal.ofReal c5 * ENNReal.ofReal (Real.exp (-H) + Lg * Real.exp (-H)) := by gcongr
        _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
    -- Markov
    set η := localBudget B ε
    have hη : 0 < η := by unfold η localBudget; positivity
    set θr := η ^ 2 / (4 * τ ^ 2)
    have hθ : 0 < θr := by positivity
    have hmk : (codebookLaw m n) {S | ENNReal.ofReal θr ≤ fisherError S τ} ≤ ENNReal.ofReal δ := by
      refine le_trans (meas_ge_le_lintegral_div (measurable_of_countable _).aemeasurable
        (by simpa using hθ) ENNReal.ofReal_ne_top) ?_
      refine le_trans (ENNReal.div_le_div_right hF _) ?_
      rw [← ENNReal.ofReal_div_of_pos hθ]
      apply ENNReal.ofReal_le_ofReal
      -- real arithmetic
      have hX : (1 + Lg) * Real.exp (-H) ≤ δ * γ ^ 2 * η ^ 2 / (8 * Real.exp 1 * (m:ℝ) ^ 2) := by
        have : (1 + Lg) * Real.exp (-H) ≤ 2 * Lg * Real.exp (-H) := by
          have := (Real.exp_pos (-H)).le; nlinarith
        linarith
      have e : c5 * (Real.exp (-H) + Lg * Real.exp (-H)) / θr =
          (8 * Real.exp 1 * (m:ℝ) ^ 2 / (γ ^ 2 * η ^ 2)) * ((1 + Lg) * Real.exp (-H)) := by
        unfold c5 θr; field_simp; ring
      rw [e]
      calc (8 * Real.exp 1 * (m:ℝ) ^ 2 / (γ ^ 2 * η ^ 2)) * ((1 + Lg) * Real.exp (-H))
          ≤ (8 * Real.exp 1 * (m:ℝ) ^ 2 / (γ ^ 2 * η ^ 2)) *
              (δ * γ ^ 2 * η ^ 2 / (8 * Real.exp 1 * (m:ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hX (by positivity)
        _ = δ := by field_simp
    -- conclude
    set A := {S : Finset (Cube m) | localAnswer B ε S τ = nullScore m τ}
    have hAc : Aᶜ ⊆ {S | ENNReal.ofReal θr ≤ fisherError S τ} := by
      intro S hS
      simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq] at hS ⊢
      by_contra hlt
      push Not at hlt
      apply hS
      unfold localAnswer
      rw [if_pos hlt.le]
    have hAcR : (codebookLaw m n).real Aᶜ ≤ δ := by
      refine le_trans (measureReal_mono hAc) ?_
      exact ENNReal.toReal_le_of_le_ofReal hδ0.le hmk
    have hun : (codebookLaw m n).real Set.univ ≤ (codebookLaw m n).real A + (codebookLaw m n).real Aᶜ := by
      rw [← Set.union_compl_self A]; exact measureReal_union_le _ _
    rw [probReal_univ] at hun
    linarith
