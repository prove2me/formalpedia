-- Prove2me | solution 1 for AdamDyn.ConstStep.lemma_8_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:07:59.488294+00:00
-- url     : https://prove2.me/submissions/d9d2ec91-6499-4d63-879f-b918f7e9ba4b

import Mathlib
import Definitions.hex_d0.hex_a1.Def_AdamDyn_ConstStep_StochasticModel

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open AdamDyn.ConstStep

lemma normsq_E {d : ℕ} (u : E d) : ‖u‖ ^ 2 = ∑ i, (u i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

lemma zNorm_sq {d : ℕ} (z : Z d) : zNorm z ^ 2 = ‖z.1‖ ^ 2 + ‖z.2.1‖ ^ 2 + ‖z.2.2‖ ^ 2 := by
  unfold zNorm; rw [Real.sq_sqrt (by positivity)]

lemma H_comp {d : ℕ} {Ξ : Type*} (gf : E d → Ξ → E d) (αbar βbar : ℝ → ℝ) (ε γ : ℝ)
    (n : ℕ) (z : Z d) (ξ : Ξ) (hγ : γ ≠ 0) (i : Fin d) :
    (HGamma gf αbar βbar ε γ n z ξ).1 i = -((1 - αbar γ ^ n)⁻¹ * (αbar γ * z.2.1 i + (1 - αbar γ) * gf z.1 ξ i) /
      (ε + (1 - βbar γ ^ n) ^ (-(1 / 2 : ℝ)) * Real.sqrt (βbar γ * z.2.2 i + (1 - βbar γ) * gf z.1 ξ i ^ 2))) ∧
    (HGamma gf αbar βbar ε γ n z ξ).2.1 i = (1 - αbar γ) / γ * (gf z.1 ξ i - z.2.1 i) ∧
    (HGamma gf αbar βbar ε γ n z ξ).2.2 i = (1 - βbar γ) / γ * (gf z.1 ξ i ^ 2 - z.2.2 i) := by
  simp only [HGamma, adamMap, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
    PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

lemma sum_four {d : ℕ} (u : E d) : ∑ i, (u i) ^ 4 ≤ ‖u‖ ^ 4 := by
  have h : ‖u‖ ^ 4 = (∑ i, (u i) ^ 2) * (∑ i, (u i) ^ 2) := by
    rw [← normsq_E]; ring
  rw [h, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have : (u i) ^ 2 ≤ ∑ j, (u j) ^ 2 :=
    Finset.single_le_sum (f := fun j => (u j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [sq_nonneg (u i)]

lemma coord_facts {d : ℕ} (αbar βbar : ℝ → ℝ) (γ : ℝ) (n : ℕ) (z : Z d)
    (hα0 : 0 ≤ αbar γ) (hα1 : αbar γ < 1) (hβ0 : 0 ≤ βbar γ) (hβ1 : βbar γ < 1)
    (h0 : n = 0 → z.2.1 = 0) (i : Fin d) :
    |z.2.1 i| ≤ |(eGamma αbar βbar γ n z).2.1 i| ∧
    αbar γ * |z.2.1 i| ≤ (1 - αbar γ ^ (n + 1)) * |(eGamma αbar βbar γ n z).2.1 i| ∧
    |z.2.2 i| ≤ |(eGamma αbar βbar γ n z).2.2 i| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [eGamma, h0 rfl]
  · have hne : n ≠ 0 := by omega
    have hpa : 0 < 1 - αbar γ ^ n := by
      have : αbar γ ^ n < 1 := pow_lt_one₀ hα0 hα1 hne
      linarith
    have hpb : 0 < 1 - βbar γ ^ n := by
      have : βbar γ ^ n < 1 := pow_lt_one₀ hβ0 hβ1 hne
      linarith
    have hpa1 : 1 - αbar γ ^ n ≤ 1 := by have := pow_nonneg hα0 n; linarith
    have hpb1 : 1 - βbar γ ^ n ≤ 1 := by have := pow_nonneg hβ0 n; linarith
    simp only [eGamma, hne, if_false, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv,
      abs_of_pos hpa, abs_of_pos hpb]
    have em : |z.2.1 i| = (1 - αbar γ ^ n) * ((1 - αbar γ ^ n)⁻¹ * |z.2.1 i|) := by
      field_simp
    have ev : |z.2.2 i| = (1 - βbar γ ^ n) * ((1 - βbar γ ^ n)⁻¹ * |z.2.2 i|) := by
      field_simp
    have hm0 : 0 ≤ (1 - αbar γ ^ n)⁻¹ * |z.2.1 i| := by positivity
    have hv0 : 0 ≤ (1 - βbar γ ^ n)⁻¹ * |z.2.2 i| := by positivity
    have key : αbar γ * (1 - αbar γ ^ n) ≤ 1 - αbar γ ^ (n + 1) := by
      rw [pow_succ]; nlinarith
    refine ⟨?_, ?_, ?_⟩
    · nlinarith
    · calc αbar γ * |z.2.1 i| = (αbar γ * (1 - αbar γ ^ n)) * ((1 - αbar γ ^ n)⁻¹ * |z.2.1 i|) := by
            rw [mul_assoc, mul_inv_cancel_left₀ hpa.ne']
        _ ≤ _ := by gcongr
    · nlinarith

lemma pt_bound {d : ℕ} {Ξ : Type*} (gf : E d → Ξ → E d) (αbar βbar : ℝ → ℝ) (ε γ A B R : ℝ)
    (n : ℕ) (z : Z d) (ξ : Ξ)
    (hα0 : 0 ≤ αbar γ) (hα1 : αbar γ < 1) (hβ0 : 0 ≤ βbar γ) (hβ1 : βbar γ < 1)
    (hγ : 0 < γ) (hε : 0 < ε) (hA : (1 - αbar γ) / γ ≤ A) (hB : (1 - βbar γ) / γ ≤ B)
    (he : zNorm (eGamma αbar βbar γ n z) ≤ R) (h0 : n = 0 → z.2.1 = 0) :
    zNorm (HGamma gf αbar βbar ε γ (n + 1) z ξ) ^ 2 ≤
      (2 / ε ^ 2 + 2 * A ^ 2 + 2 * B ^ 2) * (2 * R ^ 2 + ‖gf z.1 ξ‖ ^ 2 + ‖gf z.1 ξ‖ ^ 4) := by
  set α := αbar γ with hαdef
  set β := βbar γ with hβdef
  set g := gf z.1 ξ
  set et := eGamma αbar βbar γ n z
  have hR0 : 0 ≤ R := le_trans (Real.sqrt_nonneg _) he
  have hesq : ‖et.2.1‖ ^ 2 + ‖et.2.2‖ ^ 2 ≤ R ^ 2 := by
    have h1 := zNorm_sq et
    have h2 : zNorm et ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2
    nlinarith [sq_nonneg ‖et.1‖]
  have hq : 0 < 1 - α ^ (n + 1) := by
    have : α ^ (n + 1) < 1 := pow_lt_one₀ hα0 hα1 (by omega)
    linarith
  have hqa : 1 - α ≤ 1 - α ^ (n + 1) := by
    have : α ^ (n + 1) ≤ α := by
      calc α ^ (n + 1) = α ^ n * α := pow_succ _ _
        _ ≤ 1 * α := by gcongr; exact pow_le_one₀ hα0 hα1.le
        _ = α := one_mul _
    linarith
  have hca0 : 0 ≤ (1 - α) / γ := div_nonneg (by linarith) hγ.le
  have hcb0 : 0 ≤ (1 - β) / γ := div_nonneg (by linarith) hγ.le
  have hA0 : 0 ≤ A := le_trans hca0 hA
  have hB0 : 0 ≤ B := le_trans hcb0 hB
  -- coordinatewise bounds
  have cx : ∀ i, ((HGamma gf αbar βbar ε γ (n + 1) z ξ).1 i) ^ 2 ≤
      2 / ε ^ 2 * ((et.2.1 i) ^ 2 + (g i) ^ 2) := by
    intro i
    obtain ⟨c1, c2, c3⟩ := coord_facts αbar βbar γ n z hα0 hα1 hβ0 hβ1 h0 i
    rw [(H_comp gf αbar βbar ε γ (n + 1) z ξ hγ.ne' i).1]
    set D := ε + (1 - βbar γ ^ (n + 1)) ^ (-(1 / 2 : ℝ)) *
      Real.sqrt (βbar γ * z.2.2 i + (1 - βbar γ) * gf z.1 ξ i ^ 2)
    have hD : ε ≤ D := by
      have : 0 ≤ (1 - βbar γ ^ (n + 1)) ^ (-(1 / 2 : ℝ)) *
          Real.sqrt (βbar γ * z.2.2 i + (1 - βbar γ) * gf z.1 ξ i ^ 2) := by
        apply mul_nonneg _ (Real.sqrt_nonneg _)
        apply Real.rpow_nonneg
        have : βbar γ ^ (n + 1) ≤ 1 := pow_le_one₀ hβ0 hβ1.le
        linarith
      linarith
    have hDpos : 0 < D := lt_of_lt_of_le hε hD
    have hN : |(1 - α ^ (n + 1))⁻¹ * (α * z.2.1 i + (1 - α) * g i)| ≤ |et.2.1 i| + |g i| := by
      rw [abs_mul, abs_inv, abs_of_pos hq, inv_mul_le_iff₀ hq]
      calc |α * z.2.1 i + (1 - α) * g i| ≤ α * |z.2.1 i| + (1 - α) * |g i| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg hα0, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - α)]
        _ ≤ (1 - α ^ (n + 1)) * |et.2.1 i| + (1 - α ^ (n + 1)) * |g i| := by
            gcongr
        _ = _ := by ring
    have hX : |-((1 - α ^ (n + 1))⁻¹ * (α * z.2.1 i + (1 - α) * g i) / D)| ≤
        (|et.2.1 i| + |g i|) / ε := by
      rw [abs_neg, abs_div, abs_of_pos hDpos]
      calc _ ≤ (|et.2.1 i| + |g i|) / D := by gcongr
        _ ≤ _ := by gcongr
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hX 2
    rw [sq_abs, div_pow] at hsq
    refine hsq.trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
    nlinarith [sq_abs (et.2.1 i), sq_abs (g i), sq_nonneg (|et.2.1 i| - |g i|)]
  have cm : ∀ i, ((HGamma gf αbar βbar ε γ (n + 1) z ξ).2.1 i) ^ 2 ≤
      2 * A ^ 2 * ((et.2.1 i) ^ 2 + (g i) ^ 2) := by
    intro i
    obtain ⟨c1, c2, c3⟩ := coord_facts αbar βbar γ n z hα0 hα1 hβ0 hβ1 h0 i
    rw [(H_comp gf αbar βbar ε γ (n + 1) z ξ hγ.ne' i).2.1, mul_pow]
    have h1 : ((1 - α) / γ) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ hca0 hA 2
    have h2 : (g i - z.2.1 i) ^ 2 ≤ 2 * ((et.2.1 i) ^ 2 + (g i) ^ 2) := by
      have : (z.2.1 i) ^ 2 ≤ (et.2.1 i) ^ 2 := by
        rw [← sq_abs, ← sq_abs (et.2.1 i)]; exact pow_le_pow_left₀ (abs_nonneg _) c1 2
      nlinarith [sq_nonneg (g i + z.2.1 i)]
    calc _ ≤ A ^ 2 * (2 * ((et.2.1 i) ^ 2 + (g i) ^ 2)) := by
          apply mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have cv : ∀ i, ((HGamma gf αbar βbar ε γ (n + 1) z ξ).2.2 i) ^ 2 ≤
      2 * B ^ 2 * ((et.2.2 i) ^ 2 + (g i) ^ 4) := by
    intro i
    obtain ⟨c1, c2, c3⟩ := coord_facts αbar βbar γ n z hα0 hα1 hβ0 hβ1 h0 i
    rw [(H_comp gf αbar βbar ε γ (n + 1) z ξ hγ.ne' i).2.2, mul_pow]
    have h1 : ((1 - β) / γ) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hcb0 hB 2
    have h2 : (g i ^ 2 - z.2.2 i) ^ 2 ≤ 2 * ((et.2.2 i) ^ 2 + (g i) ^ 4) := by
      have : (z.2.2 i) ^ 2 ≤ (et.2.2 i) ^ 2 := by
        rw [← sq_abs, ← sq_abs (et.2.2 i)]; exact pow_le_pow_left₀ (abs_nonneg _) c3 2
      nlinarith [sq_nonneg (g i ^ 2 + z.2.2 i)]
    calc _ ≤ B ^ 2 * (2 * ((et.2.2 i) ^ 2 + (g i) ^ 4)) := by
          apply mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have sx := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => cx i)
  have sm := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => cm i)
  have sv := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => cv i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at sx sm sv
  rw [zNorm_sq, normsq_E, normsq_E, normsq_E]
  have nm := normsq_E et.2.1
  have nv := normsq_E et.2.2
  have ng := normsq_E g
  have g4 := sum_four g
  set Sm := ∑ i, (et.2.1 i) ^ 2
  set Sv := ∑ i, (et.2.2 i) ^ 2
  set Sg := ∑ i, (g i) ^ 2
  set Sg4 := ∑ i, (g i) ^ 4
  have e0 : 0 ≤ 2 / ε ^ 2 := by positivity
  have hn1 := sq_nonneg ‖et.2.1‖
  have hn2 := sq_nonneg ‖et.2.2‖
  have hSm : Sm ≤ R ^ 2 := by linarith
  have hSv : Sv ≤ R ^ 2 := by linarith
  have hg2 := sq_nonneg ‖g‖
  have hg4 : 0 ≤ ‖g‖ ^ 4 := by positivity
  have hRR := sq_nonneg R
  have k1 : 2 / ε ^ 2 * (Sm + Sg) ≤ 2 / ε ^ 2 * (2 * R ^ 2 + ‖g‖ ^ 2 + ‖g‖ ^ 4) := by
    apply mul_le_mul_of_nonneg_left _ e0; linarith
  have k2 : 2 * A ^ 2 * (Sm + Sg) ≤ 2 * A ^ 2 * (2 * R ^ 2 + ‖g‖ ^ 2 + ‖g‖ ^ 4) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  have k3 : 2 * B ^ 2 * (Sv + Sg4) ≤ 2 * B ^ 2 * (2 * R ^ 2 + ‖g‖ ^ 2 + ‖g‖ ^ 4) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  have kk : (2 / ε ^ 2 + 2 * A ^ 2 + 2 * B ^ 2) * (2 * R ^ 2 + ‖g‖ ^ 2 + ‖g‖ ^ 4) =
    2 / ε ^ 2 * (2 * R ^ 2 + ‖g‖ ^ 2 + ‖g‖ ^ 4) + 2 * A ^ 2 * (2 * R ^ 2 + ‖g‖ ^ 2 + ‖g‖ ^ 4)
     + 2 * B ^ 2 * (2 * R ^ 2 + ‖g‖ ^ 2 + ‖g‖ ^ 4) := by ring
  rw [kk]
  linarith

lemma rpow_aux (G p : ℝ) (hG : 0 ≤ G) (hp : 1 ≤ p) :
    (1 + G ^ 2) ^ p ≤ 2 ^ p * (1 + G ^ (2 * p)) := by
  have hp0 : 0 ≤ p := by linarith
  have e : G ^ (2 * p) = (G ^ 2) ^ p := by
    rw [Real.rpow_mul hG, Real.rpow_two]
  rw [e]
  have h2p : 0 ≤ (2:ℝ) ^ p := by positivity
  have hGp : 0 ≤ (G ^ 2) ^ p := by positivity
  rcases le_total (G ^ 2) 1 with h | h
  · calc (1 + G ^ 2) ^ p ≤ (2:ℝ) ^ p := by
          apply Real.rpow_le_rpow (by positivity) (by linarith) hp0
      _ ≤ _ := by nlinarith
  · calc (1 + G ^ 2) ^ p ≤ (2 * G ^ 2) ^ p := by
          apply Real.rpow_le_rpow (by positivity) (by linarith) hp0
      _ = 2 ^ p * (G ^ 2) ^ p := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ _ := by nlinarith

lemma fst_le_zNorm {d : ℕ} (w : Z d) : ‖w.1‖ ≤ zNorm w := by
  have := Real.abs_le_sqrt (x := ‖w.1‖) (y := ‖w.1‖ ^ 2 + ‖w.2.1‖ ^ 2 + ‖w.2.2‖ ^ 2)
    (by nlinarith [sq_nonneg ‖w.2.1‖, sq_nonneg ‖w.2.2‖])
  rwa [abs_of_nonneg (norm_nonneg _)] at this

theorem solution {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (f : E d → Ξ → ℝ) (gf : E d → Ξ → E d) (αbar βbar : ℝ → ℝ) (a b ε : ℝ)
    (h22 : Assumption22 μ f gf)
    (h25 : Assumption25 αbar βbar a b)
    (h42 : Assumption42ii μ gf 2)
    (hε : 0 < ε) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ R : ℝ, 0 < R → ∃ s : ℝ, 0 < s ∧
      (⨆ (γ : ℝ) (_ : γ ∈ Set.Ioc 0 γ0) (n : ℕ) (z : Z d)
          (_ : InZplus z ∧ zNorm (eGamma αbar βbar γ n z) ≤ R ∧ (n = 0 → z.2.1 = 0)),
        ∫⁻ ξ, ENNReal.ofReal (zNorm (HGamma gf αbar βbar ε γ (n + 1) z ξ)) ^ (1 + s) ∂μ) < ⊤ := by
  have ha : ∀ᶠ γ in 𝓝[>] (0:ℝ), (1 - αbar γ) / γ < a + 1 :=
    h25.tendsto_a.eventually (gt_mem_nhds (by linarith))
  have hb : ∀ᶠ γ in 𝓝[>] (0:ℝ), (1 - βbar γ) / γ < b + 1 :=
    h25.tendsto_b.eventually (gt_mem_nhds (by linarith))
  obtain ⟨γ0, hγ0, hsub⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).1 (ha.and hb)
  refine ⟨γ0, hγ0, fun R hR => ?_⟩
  obtain ⟨pK, hpK, hM⟩ := h42 (Metric.closedBall (0 : E d) R) (isCompact_closedBall _ _)
  set M := ⨆ x ∈ Metric.closedBall (0 : E d) R, ∫⁻ ξ, ‖gf x ξ‖ₑ ^ pK ∂μ
  set s := (pK - 2) / 2 with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  have h2s : 2 * (1 + s) = pK := by rw [hs]; ring
  refine ⟨s, hs0, ?_⟩
  set A := a + 1
  set B := b + 1
  set Kc := 2 / ε ^ 2 + 2 * A ^ 2 + 2 * B ^ 2
  have hKc : 0 ≤ Kc := by positivity
  set C := Real.sqrt (Kc * (2 * R ^ 2 + 1))
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  set D := C ^ (1 + s) * 2 ^ (1 + s)
  refine lt_of_le_of_lt (iSup_le fun γ => iSup_le fun hγ => iSup_le fun n => iSup_le fun z =>
    iSup_le fun hz => ?_) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hM⟩) : ENNReal.ofReal D * (1 + M) < ⊤)
  obtain ⟨hzp, he, h0⟩ := hz
  obtain ⟨hAγ, hBγ⟩ := hsub hγ
  obtain ⟨hα0, hα1⟩ := h25.αbar_mem γ hγ.1.le
  obtain ⟨hβ0, hβ1⟩ := h25.βbar_mem γ hγ.1.le
  have hx : z.1 ∈ Metric.closedBall (0 : E d) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : (eGamma αbar βbar γ n z).1 = z.1 := by unfold eGamma; split_ifs <;> rfl
    have := fst_le_zNorm (eGamma αbar βbar γ n z)
    rw [h1] at this; linarith
  have hpt : ∀ ξ, ENNReal.ofReal (zNorm (HGamma gf αbar βbar ε γ (n + 1) z ξ)) ^ (1 + s) ≤
      ENNReal.ofReal D * (1 + ‖gf z.1 ξ‖ₑ ^ pK) := by
    intro ξ
    set G := ‖gf z.1 ξ‖
    have hG : 0 ≤ G := norm_nonneg _
    have b1 := pt_bound gf αbar βbar ε γ A B R n z ξ hα0 hα1 hβ0 hβ1 hγ.1 hε hAγ.le hBγ.le he h0
    have b2 : zNorm (HGamma gf αbar βbar ε γ (n + 1) z ξ) ≤ C * (1 + G ^ 2) := by
      have hz0 : 0 ≤ zNorm (HGamma gf αbar βbar ε γ (n + 1) z ξ) := Real.sqrt_nonneg _
      have : zNorm (HGamma gf αbar βbar ε γ (n + 1) z ξ) ^ 2 ≤ (C * (1 + G ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        refine b1.trans ?_
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hKc
        nlinarith [sq_nonneg G, sq_nonneg R, pow_nonneg hG 4, mul_nonneg (sq_nonneg R) (sq_nonneg G)]
      exact (pow_le_pow_iff_left₀ hz0 (by positivity) (by norm_num)).1 this
    have hz0 : 0 ≤ zNorm (HGamma gf αbar βbar ε γ (n + 1) z ξ) := Real.sqrt_nonneg _
    have b3 : zNorm (HGamma gf αbar βbar ε γ (n + 1) z ξ) ^ (1 + s) ≤ D * (1 + G ^ pK) := by
      calc _ ≤ (C * (1 + G ^ 2)) ^ (1 + s) := Real.rpow_le_rpow hz0 b2 (by linarith)
        _ = C ^ (1 + s) * (1 + G ^ 2) ^ (1 + s) := Real.mul_rpow hC (by positivity)
        _ ≤ C ^ (1 + s) * (2 ^ (1 + s) * (1 + G ^ (2 * (1 + s)))) := by
          gcongr; exact rpow_aux G (1 + s) hG (by linarith)
        _ = D * (1 + G ^ pK) := by rw [h2s]; ring
    rw [ENNReal.ofReal_rpow_of_nonneg hz0 (by linarith), ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg hG (by linarith), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal b3
  calc _ ≤ ∫⁻ ξ, ENNReal.ofReal D * (1 + ‖gf z.1 ξ‖ₑ ^ pK) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal D * (1 + ∫⁻ ξ, ‖gf z.1 ξ‖ₑ ^ pK ∂μ) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_left measurable_const]
      simp
    _ ≤ _ := by
      gcongr
      exact le_iSup₂ (f := fun x (_ : x ∈ Metric.closedBall (0 : E d) R) =>
        ∫⁻ ξ, ‖gf x ξ‖ₑ ^ pK ∂μ) z.1 hx
