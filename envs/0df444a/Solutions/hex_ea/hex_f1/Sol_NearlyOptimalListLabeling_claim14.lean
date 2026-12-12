-- Prove2me | solution 1 for NearlyOptimalListLabeling.claim14
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @rainrat
-- created : 2026-12-12T01:04:22.980923+00:00
-- url     : https://prove2.me/submissions/adb9754a-6925-417a-bf74-44931405777e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_0a.hex_a9.Thm_NearlyOptimalListLabeling_lemma21
import Definitions.hex_24.hex_45.Def_NearlyOptimalListLabeling_Problem

open MeasureTheory ProbabilityTheory Filter
open NearlyOptimalListLabeling

theorem solution :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b ≥ b₀, ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ,
      ∀ n ≥ n₀,
        let K := ⌊2 * logLog n⌋₊
        let β := b * logLog n ^ 2
        ∀ (r : ℕ), (r : ℝ) ≤ 2 * logSize n →
        ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (X : Fin r → Ω → ℝ),
          BoundedIncrements μ X (3 / β) →
          SecondMomentDrift μ X (100 * K / β) ((1 / 2 : ℝ) ^ K) →
          μ.real {ω | processSum X ω < -(1 / 5 : ℝ)} ≤ C / logSize n ^ 3 := by
  refine ⟨48000, by norm_num, fun b hb => ?_⟩
  have hbpos : 0 < b := by linarith
  have hbne : b ≠ 0 := hbpos.ne'
  refine ⟨3, by norm_num, ?_⟩
  -- `logLog n / logSize n → 0`, used to make `2rC'/B' ≤ 1/5` for large `n`.
  have htendS : Tendsto (fun n : ℕ => logSize n) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => ((max n 4 : ℕ) : ℝ)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro N
      refine ⟨⌈N⌉₊, fun n hn => ?_⟩
      have h2 : ⌈N⌉₊ ≤ max n 4 := le_trans hn (le_max_left _ _)
      have h3 : (⌈N⌉₊ : ℝ) ≤ ((max n 4 : ℕ) : ℝ) := by exact_mod_cast h2
      exact le_trans (Nat.le_ceil N) h3
    exact (Real.tendsto_logb_atTop (show (1 : ℝ) < 2 by norm_num)).comp h1
  have htend : Tendsto (fun n : ℕ => logLog n / logSize n) atTop (nhds 0) := by
    have hlim : Tendsto (fun y : ℝ => Real.logb 2 y / y) atTop (nhds 0) :=
      (Real.isLittleO_logb_id_atTop (b := (2 : ℝ))).tendsto_div_nhds_zero
    exact hlim.comp htendS
  have hev : ∀ᶠ n in atTop, logLog n / logSize n < 5 / (2 * b) :=
    htend.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 5 / (2 * b)))
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 hev
  refine ⟨max 16 N1, ?_⟩
  intro n hn
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hnN1 : N1 ≤ n := le_trans (le_max_right _ _) hn
  refine fun r hr Ω _ μ _ X hbound hsecond => ?_
  set L := logLog n with hLdef
  set S := logSize n with hSdef
  set K := ⌊2 * L⌋₊ with hKdef
  set β := b * L ^ 2 with hβdef
  -- Basic size facts for `n ≥ 16`: `4 ≤ S`, `2 ≤ L`.
  have hmaxn : (16 : ℝ) ≤ ((max n 4 : ℕ) : ℝ) := by
    have h : 16 ≤ max n 4 := le_trans hn16 (le_max_left _ _)
    exact_mod_cast h
  have hSge4 : (4 : ℝ) ≤ S := by
    have h := Real.logb_le_logb_of_le (show (1 : ℝ) < 2 by norm_num)
      (show (0 : ℝ) < 16 by norm_num) hmaxn
    have h16 : Real.logb 2 (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow]; simp
    rw [h16] at h
    exact h
  have hSpos : 0 < S := by linarith
  have hSne : S ≠ 0 := hSpos.ne'
  have hL2 : (2 : ℝ) ≤ L := by
    have h := Real.logb_le_logb_of_le (show (1 : ℝ) < 2 by norm_num)
      (show (0 : ℝ) < 4 by norm_num) hSge4
    have h4 : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]; simp
    rw [h4] at h
    exact h
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hLne : L ≠ 0 := hL0.ne'
  have hSeq : (2 : ℝ) ^ L = S := Real.rpow_logb (by norm_num) (by norm_num) hSpos
  have hlogS : Real.log S = L * Real.log 2 := by
    have hlog2 : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have e1 : L = Real.log S / Real.log 2 := by
      simp only [hLdef, hSdef, logLog, Real.logb]
    rw [e1, div_mul_cancel₀ _ hlog2]
  have hlog2le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hlog2nn : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  -- Facts about `K = ⌊2L⌋₊`.
  have hKle : (K : ℝ) ≤ 2 * L := by
    rw [hKdef]
    exact Nat.floor_le (by linarith)
  have hKgt : 2 * L - 1 ≤ (K : ℝ) := by
    have h := Nat.lt_floor_add_one (2 * L)
    rw [← hKdef] at h
    linarith
  have hKgeL : L ≤ (K : ℝ) := by linarith [hKgt, hL1]
  have hKpos : (0 : ℝ) < K := by linarith [hKgeL, hL1]
  have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
  -- Facts about `β = bL²`.
  have hbL2 : (200 : ℝ) ≤ b * L := by
    have h := mul_le_mul hb hL1 (by norm_num) hbpos.le
    linarith
  have hbL16000 : (16000 : ℝ) ≤ b * L := by
    have h := mul_le_mul hb hL2 (by norm_num) hbpos.le
    linarith
  have hβpos : 0 < β := by
    rw [hβdef]; exact mul_pos hbpos (pow_pos hL0 2)
  have hβne : β ≠ 0 := hβpos.ne'
  have hB'pos : 0 < 100 * (K : ℝ) / β := div_pos (mul_pos (by norm_num) hKpos) hβpos
  have hB1 : 100 * (K : ℝ) / β ≤ 1 := by
    rw [div_le_one hβpos]
    calc 100 * (K : ℝ) ≤ 100 * (2 * L) := by linarith [hKle]
      _ = 200 * L := by ring
      _ ≤ (b * L) * L := mul_le_mul_of_nonneg_right hbL2 hL0.le
      _ = β := by rw [hβdef]; ring
  have h4A : 4 * (3 / β) ≤ 100 * (K : ℝ) / β := by
    have heq : 4 * (3 / β) = 12 / β := by ring
    rw [heq]
    exact div_le_div_of_nonneg_right (by linarith [hKgeL, hL2]) hβpos.le
  -- The bound `(1/2)^K ≤ 2/S²`.
  have hC' : ((1 : ℝ) / 2) ^ K ≤ 2 / S ^ 2 := by
    have h2K : S ^ 2 / 2 ≤ (2 : ℝ) ^ K := by
      have hstep1 : (2 : ℝ) ^ (2 * L - 1) ≤ (2 : ℝ) ^ ((K : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hKgt
      rw [Real.rpow_natCast] at hstep1
      have hstep2 : (2 : ℝ) ^ (2 * L - 1) = S ^ 2 / 2 := by
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        have e1 : (2 : ℝ) ^ (2 * L) = S ^ 2 := by
          have e2 : (2 : ℝ) ^ (2 * L) = ((2 : ℝ) ^ L) ^ (2 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1; ring
          rw [e2, Real.rpow_two, hSeq]
        rw [e1, Real.rpow_one]
      rw [hstep2] at hstep1
      exact hstep1
    calc ((1 : ℝ) / 2) ^ K = 1 / ((2 : ℝ) ^ K) := by rw [div_pow, one_pow]
      _ ≤ 1 / (S ^ 2 / 2) :=
          one_div_le_one_div_of_le (div_pos (pow_pos hSpos 2) (by norm_num)) h2K
      _ = 2 / S ^ 2 := by rw [one_div, inv_div]
  -- The bound `2r(1/2)^K / B' ≤ 1/5`.
  have hnum : 2 * (r : ℝ) * ((1 : ℝ) / 2) ^ K ≤ 8 / S := by
    have hCnn : 0 ≤ ((1 : ℝ) / 2) ^ K := by positivity
    have h1 : 2 * (r : ℝ) ≤ 2 * (2 * S) := by linarith [hr]
    have h2r : 2 * (r : ℝ) * ((1 : ℝ) / 2) ^ K ≤ 2 * (2 * S) * (2 / S ^ 2) :=
      mul_le_mul h1 hC' hCnn (by linarith [hr, hSpos, Nat.cast_nonneg (α := ℝ) r])
    refine le_trans h2r ?_
    have heq : 2 * (2 * S) * (2 / S ^ 2) = 8 / S := by field_simp [hSne] <;> ring
    rw [heq]
  have hB'ge : 100 / (b * L) ≤ 100 * (K : ℝ) / β := by
    have heq : 100 * L / β = 100 / (b * L) := by
      rw [hβdef, pow_two, ← mul_assoc]
      exact mul_div_mul_right 100 (b * L) hLne
    rw [← heq]
    exact div_le_div_of_nonneg_right (by linarith [hKgeL]) hβpos.le
  have h2rCB : 2 * (r : ℝ) * ((1 : ℝ) / 2) ^ K / (100 * (K : ℝ) / β) ≤ 1 / 5 := by
    have hstep : 2 * (r : ℝ) * ((1 : ℝ) / 2) ^ K / (100 * (K : ℝ) / β)
        ≤ (8 / S) / (100 * (K : ℝ) / β) :=
      div_le_div_of_nonneg_right hnum hB'pos.le
    have hstep2 : (8 / S) / (100 * (K : ℝ) / β) ≤ (8 / S) / (100 / (b * L)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hB'ge
    refine le_trans hstep (le_trans hstep2 ?_)
    have heq : (8 / S) / (100 / (b * L)) = (2 * b / 25) * (L / S) := by
      field_simp [hSne, hbne, hLne] <;> ring
    rw [heq]
    have hlt := hN1 n hnN1
    have hmul : (2 * b / 25) * (L / S) < (2 * b / 25) * (5 / (2 * b)) :=
      mul_lt_mul_of_pos_left hlt (by positivity)
    have heq2 : (2 * b / 25) * (5 / (2 * b)) = 1 / 5 := by field_simp [hbne] <;> ring
    linarith [hmul.le, heq2]
  have h16B : 16 * (100 * (K : ℝ) / β) ≤ 1 / 5 := by
    have h1 : 100 * (K : ℝ) / β ≤ 200 / (b * L) := by
      have heq : 200 * L / β = 200 / (b * L) := by
        rw [hβdef, pow_two, ← mul_assoc]
        exact mul_div_mul_right 200 (b * L) hLne
      rw [← heq]
      exact div_le_div_of_nonneg_right (by linarith [hKle]) hβpos.le
    have h2 : (16 : ℝ) * (200 / (b * L)) ≤ 1 / 5 := by
      have heq : (16 : ℝ) * (200 / (b * L)) = 3200 / (b * L) := by ring
      rw [heq, div_le_iff₀ (mul_pos hbpos hL0)]
      linarith [hbL16000]
    linarith [h1, h2, hB'pos.le]
  -- `VarianceDrift` from `SecondMomentDrift`, via `condVar ≤ condExp sq`.
  have hvar : VarianceDrift μ X (100 * (K : ℝ) / β) (((1 : ℝ) / 2) ^ K) := by
    have hle1 : ∀ i, ∀ᵐ ω ∂μ, conditionalVariance μ X i ω ≤ conditionalSecond μ X i ω := by
      intro i
      have hmem : MemLp (X i) 2 μ := by
        apply MemLp.of_bound ((hbound.1 i).aestronglyMeasurable) (3 / β)
        filter_upwards [hbound.2] with ω hω
        have hi := hω i
        simpa [Real.norm_eq_abs] using hi
      have hm : earlier X i ≤ (inferInstance : MeasurableSpace Ω) := by
        unfold earlier
        apply iSup_le
        intro j
        exact measurable_iff_comap_le.mp (hbound.1 _)
      have h := ProbabilityTheory.condVar_ae_le_condExp_sq (m := earlier X i) hm hmem
      exact h
    have hle_all : ∀ᵐ ω ∂μ, ∀ i, conditionalVariance μ X i ω ≤ conditionalSecond μ X i ω :=
      ae_all_iff.2 hle1
    have hsec2 : ∀ᵐ ω ∂μ, ∀ i, conditionalSecond μ X i ω
        ≤ (100 * (K : ℝ) / β) * conditionalMean μ X i ω + ((1 : ℝ) / 2) ^ K := hsecond
    filter_upwards [hsec2, hle_all] with ω hsec hle i
    exact le_trans (hle i) (hsec i)
  -- The final exponential bound `3exp(-(1/5)/(16B')) ≤ 3/S³`.
  have hfin : 3 * Real.exp (-(1 / 5) / (16 * (100 * (K : ℝ) / β))) ≤ 3 / S ^ 3 := by
    have hexp_arg : (3 : ℝ) * Real.log S ≤ (1 / 5) / (16 * (100 * (K : ℝ) / β)) := by
      have heq1 : (1 / 5) / (16 * (100 * (K : ℝ) / β)) = β / (8000 * (K : ℝ)) := by
        field_simp [hβne, hKne] <;> ring
      rw [heq1]
      have hstep : (b * L) / 16000 ≤ β / (8000 * (K : ℝ)) := by
        have heq2 : β / (8000 * (K : ℝ)) = (b * L ^ 2) / (8000 * (K : ℝ)) := by rw [hβdef]
        rw [heq2]
        have heq3 : (b * L) / 16000 = (b * L ^ 2) / (16000 * L) := by
          field_simp [hLne] <;> ring
        rw [heq3]
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        linarith [hKle]
      have hstep2 : 3 * Real.log S ≤ (b * L) / 16000 := by
        rw [hlogS]
        have h3L : 3 * (L * Real.log 2) ≤ 3 * L := by
          have hnn : 0 ≤ L * (1 - Real.log 2) :=
            mul_nonneg hL0.le (sub_nonneg.mpr hlog2le1)
          linarith [hnn]
        have h3L2 : 3 * L ≤ (b * L) / 16000 := by
          have h := mul_le_mul_of_nonneg_right hb hL0.le
          linarith [h]
        linarith [h3L, h3L2]
      linarith [hstep, hstep2]
    have hexp : Real.exp (-(1 / 5) / (16 * (100 * (K : ℝ) / β))) ≤ 1 / S ^ 3 := by
      have h1 : Real.exp (-(1 / 5) / (16 * (100 * (K : ℝ) / β)))
          ≤ Real.exp (-(3 * Real.log S)) := by
        apply Real.exp_le_exp.mpr
        have heq : (-(1 / 5 : ℝ)) / (16 * (100 * (K : ℝ) / β))
            = -((1 / 5) / (16 * (100 * (K : ℝ) / β))) :=
          neg_div (16 * (100 * (K : ℝ) / β)) (1 / 5)
        rw [heq]
        exact neg_le_neg hexp_arg
      refine le_trans h1 ?_
      have h2 : Real.exp (3 * Real.log S) = S ^ 3 := by
        have e : (3 : ℝ) * Real.log S = ((3 : ℕ) : ℝ) * Real.log S := by norm_num
        rw [e, Real.exp_nat_mul, Real.exp_log hSpos]
      exact le_of_eq (by rw [Real.exp_neg, h2, one_div])
    calc 3 * Real.exp (-(1 / 5) / (16 * (100 * (K : ℝ) / β)))
        ≤ 3 * (1 / S ^ 3) := mul_le_mul_of_nonneg_left hexp (by norm_num)
      _ = 3 / S ^ 3 := by ring
  -- Apply Lemma 21 with `q = 1/5`, `A = 3/β`, `B = 100K/β`, `C = (1/2)^K`.
  have h21 := lemma21 μ X (show (0 : ℝ) < 3 / β from div_pos (by norm_num) hβpos)
    hB'pos (pow_pos (by norm_num) K) h4A hB1 hbound hvar
    (show max (2 * (r : ℝ) * ((1 : ℝ) / 2) ^ K / (100 * (K : ℝ) / β))
      (16 * (100 * (K : ℝ) / β)) ≤ 1 / 5 from max_le h2rCB h16B)
  refine le_trans h21 ?_
  exact hfin
