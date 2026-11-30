-- Prove2me | solution 1 for QMatVecLB.ConvexOpt.corollary_6_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:52:09.615128+00:00
-- url     : https://prove2.me/submissions/d0390687-24ba-42fc-a6be-ccf15d85fc26

import Mathlib
import Definitions.hex_4b.hex_4d.Def_QMatVecLB_ConvexOpt_Optimization
import Theorems.hex_be.hex_20.Thm_QMatVecLB_CO2_amp_bound
import Theorems.hex_31.hex_a8.Thm_QMatVecLB_CO2_hard_instance
import Theorems.hex_e5.hex_be.Thm_QMatVecLB_CO2_good_tail
import Theorems.hex_47.hex_ea.Thm_QMatVecLB_CO2_witness_sq
import Theorems.hex_12.hex_f3.Thm_QMatVecLB_CO2_witness_corr
import Theorems.hex_a2.hex_df.Thm_QMatVecLB_CO2_witness_orth_alg
import Theorems.hex_df.hex_b6.Thm_QMatVecLB_CO2_alg_facts
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
namespace QMatVecLB.CO2.Main
open QMatVecLB.ConvexOpt QMatVecLB.CO2
lemma decPsi_nonneg (V : ℝ) : 0 ≤ decPsi V := by
  unfold decPsi; split_ifs <;> positivity
lemma decPsi_le_one (V : ℝ) : decPsi V ≤ 1 := by
  unfold decPsi; split_ifs with h
  · rw [Real.exp_le_one_iff]
    have : 0 < 1 / (2 * V) := by positivity
    linarith
  · norm_num
lemma ampStat_mem {Z : Type} [Fintype Z] (r : ℕ) (p val : Z → ℝ) (hp : ∀ z, 0 ≤ p z)
    (hsum : ∑ z, p z = 1) : 0 ≤ ampStat r p val ∧ ampStat r p val ≤ 1 := by
  have hw : ∑ z : Fin r → Z, ∏ l, p (z l) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin r) (j : Z) => p j)]
    simp [hsum]
  unfold ampStat
  constructor
  · apply Finset.sum_nonneg
    intro z _
    exact mul_nonneg (Finset.prod_nonneg fun l _ => hp _) (decPsi_nonneg _)
  · calc _ ≤ ∑ z : Fin r → Z, ∏ l, p (z l) := by
          apply Finset.sum_le_sum
          intro z _
          have h0 := Finset.prod_nonneg (fun l (_ : l ∈ Finset.univ) => hp (z l))
          have h1 := decPsi_le_one (medianVal fun l => val (z l))
          nlinarith
      _ = 1 := hw
lemma abs_le_amgm (x l : ℝ) (hl : 0 < l) : |x| ≤ (l * x ^ 2 + 1 / l) / 2 := by
  have h : 0 ≤ (l * |x| - 1) ^ 2 / l := by positivity
  have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
  have : (l * |x| - 1) ^ 2 / l = l * x ^ 2 + 1 / l - 2 * |x| := by
    field_simp
    rw [← hx2]; ring
  linarith
noncomputable def valF {n k : ℕ} [NeZero n] {W : Type} [Fintype W] {t : ℕ}
    (alg : QueryAlg (FunQuery n k) W (RVec n) t) (z : FunQuery n k × W) : ℝ :=
  -(2 * (n : ℝ) ^ 12) * (alg.output z) 0
noncomputable def epsOne (n r : ℕ) : ℝ := 2 * (1 / (n : ℝ) ^ 5) + (19 / 20 : ℝ) ^ r
lemma close_bound {n k : ℕ} [NeZero n] {W : Type} [Fintype W] {t : ℕ}
    (alg : QueryAlg (FunQuery n k) W (RVec n) t)
    (halg : ∀ f : RVec n → ℝ, FunctionClass n f →
      (2 / 3 : ℝ) ≤ alg.prob (funPhase (unitBall n) f) (optimizerSuccess f))
    (r : ℕ) (A : RMat n) :
    |decPsi (invCorner A) - ampStat r (outProb alg A) (valF alg)| ≤
      epsOne n r + (goodSet n)ᶜ.indicator (fun _ => (1 : ℝ)) A := by
  obtain ⟨htot, -⟩ := alg_facts (Y := RVec n) alg
  have hpnn : ∀ z, 0 ≤ outProb alg A z := fun z => by unfold outProb; positivity
  have hOm := ampStat_mem r (outProb alg A) (valF alg) hpnn (htot A)
  have hε : 0 ≤ epsOne n r := by unfold epsOne; positivity
  by_cases hA : A ∈ goodSet n
  · have hBA : A ∉ (goodSet n)ᶜ := by simp [hA]
    rw [Set.indicator_of_notMem hBA, add_zero]
    obtain ⟨hfc, hopt⟩ := hard_instance n A hA
    have hs := halg _ hfc
    classical
    have hsucc : (2 / 3 : ℝ) ≤ ∑ z, if optimizerSuccess (hardF (hardAlpha n) (hardBeta n) A)
        (alg.output z) then outProb alg A z else 0 := by
      convert hs using 1
      unfold QueryAlg.prob outProb
      refine Finset.sum_congr rfl (fun z _ => ?_)
      congr 1
    have := amp_bound r (outProb alg A) (valF alg)
      (fun z => optimizerSuccess (hardF (hardAlpha n) (hardBeta n) A) (alg.output z))
      (invCorner A) (1 / (n : ℝ) ^ 5) hpnn (htot A) hsucc
      (fun z hz => hopt _ hz)
    rw [abs_sub_comm]
    exact this
  · have hBA : A ∈ (goodSet n)ᶜ := by simp [hA]
    rw [Set.indicator_of_mem hBA]
    have h1 := decPsi_nonneg (invCorner A)
    have h2 := decPsi_le_one (invCorner A)
    rw [abs_le]; constructor <;> linarith [hOm.1, hOm.2]
lemma aux1 (x : ℝ) (hx : 4 ≤ x) : x + 1 ≤ x ^ 2 := by nlinarith
lemma aux2 (x : ℝ) (hx : 4 ≤ x) : x + 1 ≤ 2 * x := by linarith
lemma numerics (F E μ C ε x : ℝ) (hF : 0 < F) (hx4 : 4 ≤ x) (hxC : 8 * (1 + |C|) ≤ x)
    (hE : E ≤ F ^ 2 * x ^ 2 * (x + 1)) (hμ : μ ≤ C / x ^ 5) (hε0 : 0 ≤ ε)
    (hε : ε * x ^ 2 ≤ 1 / 10) :
    ε * ((1 / (F * x ^ 2) * E + 1 / (1 / (F * x ^ 2))) / 2) +
      (1 / (F * x ^ 4) * E + μ / (1 / (F * x ^ 4))) / 2 < F / (2 * Real.sqrt 2) := by
  have hx : 0 < x := by linarith
  have hFx2 : 0 < F * x ^ 2 := by positivity
  have hFx4 : 0 < F * x ^ 4 := by positivity
  have a1 : 1 / (F * x ^ 2) * E ≤ F * (x + 1) := by
    calc 1 / (F * x ^ 2) * E ≤ 1 / (F * x ^ 2) * (F ^ 2 * x ^ 2 * (x + 1)) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ = F * (x + 1) := by field_simp
  have a2 : 1 / (1 / (F * x ^ 2)) = F * x ^ 2 := by field_simp
  have a3 : F * (x + 1) ≤ F * x ^ 2 := mul_le_mul_of_nonneg_left (aux1 x hx4) hF.le
  have T1 : ε * ((1 / (F * x ^ 2) * E + 1 / (1 / (F * x ^ 2))) / 2) ≤ F / 10 := by
    rw [a2]
    have b : (1 / (F * x ^ 2) * E + F * x ^ 2) / 2 ≤ F * x ^ 2 := by linarith
    calc ε * ((1 / (F * x ^ 2) * E + F * x ^ 2) / 2) ≤ ε * (F * x ^ 2) :=
          mul_le_mul_of_nonneg_left b hε0
      _ = F * (ε * x ^ 2) := by ring
      _ ≤ F * (1 / 10) := mul_le_mul_of_nonneg_left hε hF.le
      _ = F / 10 := by ring
  have c1 : 1 / (F * x ^ 4) * E ≤ F * (x + 1) / x ^ 2 := by
    calc 1 / (F * x ^ 4) * E ≤ 1 / (F * x ^ 4) * (F ^ 2 * x ^ 2 * (x + 1)) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ = F * (x + 1) / x ^ 2 := by field_simp
  have c2 : F * (x + 1) / x ^ 2 ≤ 2 * F / x := by
    rw [div_le_div_iff₀ (by positivity) hx]
    have := aux2 x hx4
    have : F * (x + 1) * x ≤ 2 * F * x * x := by
      have h := mul_le_mul_of_nonneg_left this (le_of_lt (mul_pos hF hx))
      linarith
    nlinarith
  have c3 : μ / (1 / (F * x ^ 4)) ≤ C / x ^ 5 * (F * x ^ 4) := by
    rw [div_div_eq_mul_div, div_one]
    exact mul_le_mul_of_nonneg_right hμ hFx4.le
  have c4 : C / x ^ 5 * (F * x ^ 4) = F * C / x := by field_simp
  have c5 : F * C / x ≤ F * |C| / x :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self C) hF.le) hx.le
  have c6 : 2 * F / x + F * |C| / x = F * ((2 + |C|) / x) := by ring
  have c7 : (2 + |C|) / x ≤ 1 / 4 := by
    rw [div_le_iff₀ hx]; have := abs_nonneg C; linarith
  have c8 : F * ((2 + |C|) / x) ≤ F / 4 := by
    have := mul_le_mul_of_nonneg_left c7 hF.le; linarith
  have T2 : (1 / (F * x ^ 4) * E + μ / (1 / (F * x ^ 4))) / 2 ≤ F / 8 := by linarith
  have hsqrt : Real.sqrt 2 < 1.42 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have : F / 10 + F / 8 < F / (2 * Real.sqrt 2) := by
    rw [lt_div_iff₀ (by positivity)]
    have : (F / 10 + F / 8) * (2 * Real.sqrt 2) < (F / 10 + F / 8) * (2 * 1.42) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    linarith
  linarith
lemma eps_bound (n r : ℕ) (hn4 : 4 ≤ n) (hr : (19 / 20 : ℝ) ^ r ≤ 1 / (20 * (n : ℝ) ^ 2)) :
    epsOne n r * (n : ℝ) ^ 2 ≤ 1 / 10 := by
  have hn4r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hnpos : (0 : ℝ) < n := by linarith
  have h5 : 2 * (1 / (n : ℝ) ^ 5) * (n : ℝ) ^ 2 ≤ 1 / 32 := by
    have e : 2 * (1 / (n : ℝ) ^ 5) * (n : ℝ) ^ 2 = 2 / (n : ℝ) ^ 3 := by field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hn4r 3
    norm_num at this ⊢; linarith
  have h6 : (19 / 20 : ℝ) ^ r * (n : ℝ) ^ 2 ≤ 1 / 20 := by
    calc (19 / 20 : ℝ) ^ r * (n : ℝ) ^ 2 ≤ 1 / (20 * (n : ℝ) ^ 2) * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hr (by positivity)
      _ = 1 / 20 := by field_simp
  unfold epsOne
  have : (2 * (1 / (n : ℝ) ^ 5) + (19 / 20 : ℝ) ^ r) * (n : ℝ) ^ 2 =
      2 * (1 / (n : ℝ) ^ 5) * (n : ℝ) ^ 2 + (19 / 20 : ℝ) ^ r * (n : ℝ) ^ 2 := by ring
  rw [this]; linarith
theorem key (C : ℝ) (hC : ∀ n : ℕ, 1 ≤ n → (gaussMat n (goodSet n)ᶜ).toReal ≤ C / (n : ℝ) ^ 5)
    (hGm : ∀ n : ℕ, MeasurableSet (goodSet n))
    (n : ℕ) [NeZero n] (hn4 : 4 ≤ n) (hnC : 8 * (1 + |C|) ≤ (n : ℝ))
    (k : ℕ) (W : Type) [Fintype W] (t : ℕ) (alg : QueryAlg (FunQuery n k) W (RVec n) t)
    (halg : ∀ f : RVec n → ℝ, FunctionClass n f →
      (2 / 3 : ℝ) ≤ alg.prob (funPhase (unitBall n) f) (optimizerSuccess f))
    (r : ℕ) (hr : (19 / 20 : ℝ) ^ r ≤ 1 / (20 * (n : ℝ) ^ 2)) : n ≤ 2 * t * r := by
  by_contra hlt
  push Not at hlt
  have hn4r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hBm : MeasurableSet (goodSet n)ᶜ := (hGm n).compl
  obtain ⟨hqm, hq2i, hq2⟩ := witness_sq n
  obtain ⟨hcorri, hcorr⟩ := witness_corr n
  obtain ⟨htot, hPm⟩ := alg_facts (Y := RVec n) alg
  have hpnn : ∀ A z, 0 ≤ outProb alg A z := fun A z => by unfold outProb; positivity
  have horth : ∫ A, witness A * ampStat r (outProb alg A) (valF alg) ∂gaussMat n = 0 :=
    witness_orth_alg alg r hlt (fun z => decPsi (medianVal fun l => valF alg (z l)))
  have hqi : Integrable (fun A => witness A) (gaussMat n) := by
    refine Integrable.mono' ((hq2i.add (integrable_const (1 : ℝ))).div_const 2)
      hqm.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall (fun A => ?_)
    have := abs_le_amgm (witness A) 1 one_pos
    simp only [Real.norm_eq_abs]
    simpa using this
  have hOm : Measurable (fun A => ampStat r (outProb alg A) (valF alg)) := by
    simp only [ampStat]
    refine Finset.measurable_sum _ (fun z _ => ?_)
    exact (Finset.measurable_prod _ (fun l _ => hPm (z l))).mul_const _
  have hqOi : Integrable (fun A => witness A * ampStat r (outProb alg A) (valF alg))
      (gaussMat n) := by
    refine Integrable.mono' hqi.abs (hqm.mul hOm).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall (fun A => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h3 := ampStat_mem r (outProb alg A) (valF alg) (hpnn A) (htot A)
    have : |ampStat r (outProb alg A) (valF alg)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [h3.1, h3.2]
    have := mul_le_mul_of_nonneg_left this (abs_nonneg (witness A))
    linarith
  set F : ℝ := ((n - 1).factorial : ℝ) with hF
  have hFpos : 0 < F := by positivity
  have hfact : (n.factorial : ℝ) * ((n + 1).factorial : ℝ) = F ^ 2 * (n : ℝ) ^ 2 * (n + 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [hF, Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast; ring
  set E : ℝ := ∫ A, witness A ^ 2 ∂gaussMat n with hE
  have hEle : E ≤ F ^ 2 * (n : ℝ) ^ 2 * (n + 1) := hfact ▸ hq2
  set l1 : ℝ := 1 / (F * (n : ℝ) ^ 2) with hl1
  set l2 : ℝ := 1 / (F * (n : ℝ) ^ 4) with hl2
  have hl1p : 0 < l1 := by positivity
  have hl2p : 0 < l2 := by positivity
  set ε := epsOne n r with hεdef
  have hε0 : 0 ≤ ε := by simp only [hεdef, epsOne]; positivity
  let ind : RMat n → ℝ := (goodSet n)ᶜ.indicator (fun _ => (1 : ℝ))
  have hind : Integrable ind (gaussMat n) := (integrable_const (1 : ℝ)).indicator hBm
  let G : RMat n → ℝ := fun A => ε * ((l1 * witness A ^ 2 + 1 / l1) / 2) +
    (l2 * witness A ^ 2 + ind A / l2) / 2
  have hGi : Integrable G (gaussMat n) := by
    refine (((hq2i.const_mul l1).add (integrable_const _)).div_const 2 |>.const_mul ε).add ?_
    exact ((hq2i.const_mul l2).add (hind.div_const l2)).div_const 2
  have hpt : ∀ A, |witness A * (decPsi (invCorner A) - ampStat r (outProb alg A) (valF alg))|
      ≤ G A := by
    intro A
    have hc := close_bound alg halg r A
    have a1 := abs_le_amgm (witness A) l1 hl1p
    have a2 := abs_le_amgm (witness A) l2 hl2p
    rw [abs_mul]
    have hq0 := abs_nonneg (witness A)
    have step := mul_le_mul_of_nonneg_left hc hq0
    have hsplit : |witness A| * (epsOne n r + ind A) = ε * |witness A| + ind A * |witness A| := by
      simp only [hεdef]; ring
    by_cases hA : A ∈ (goodSet n)ᶜ
    · have h1 : ind A = 1 := Set.indicator_of_mem hA _
      have : ind A * |witness A| ≤ (l2 * witness A ^ 2 + ind A / l2) / 2 := by
        rw [h1, one_mul]; simpa using a2
      have : ε * |witness A| ≤ ε * ((l1 * witness A ^ 2 + 1 / l1) / 2) :=
        mul_le_mul_of_nonneg_left a1 hε0
      show _ ≤ ε * ((l1 * witness A ^ 2 + 1 / l1) / 2) + (l2 * witness A ^ 2 + ind A / l2) / 2
      linarith
    · have h0 : ind A = 0 := Set.indicator_of_notMem hA _
      have : 0 ≤ (l2 * witness A ^ 2 + ind A / l2) / 2 := by
        rw [h0]; have := sq_nonneg (witness A); positivity
      have : ε * |witness A| ≤ ε * ((l1 * witness A ^ 2 + 1 / l1) / 2) :=
        mul_le_mul_of_nonneg_left a1 hε0
      have : ind A * |witness A| = 0 := by rw [h0, zero_mul]
      show _ ≤ ε * ((l1 * witness A ^ 2 + 1 / l1) / 2) + (l2 * witness A ^ 2 + ind A / l2) / 2
      linarith
  have hint : |∫ A, witness A * (decPsi (invCorner A) - ampStat r (outProb alg A) (valF alg))
      ∂gaussMat n| ≤ ∫ A, G A ∂gaussMat n := by
    calc _ ≤ ∫ A, |witness A * (decPsi (invCorner A) - ampStat r (outProb alg A) (valF alg))|
          ∂gaussMat n := abs_integral_le_integral_abs
      _ ≤ ∫ A, G A ∂gaussMat n := by
          apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun A => abs_nonneg _) hGi
          exact Filter.Eventually.of_forall hpt
  have hlhs : ∫ A, witness A * (decPsi (invCorner A) - ampStat r (outProb alg A) (valF alg))
      ∂gaussMat n = -F / (2 * Real.sqrt 2) := by
    have : (fun A => witness A * (decPsi (invCorner A) - ampStat r (outProb alg A) (valF alg))) =
        fun A => witness A * decPsi (invCorner A) -
          witness A * ampStat r (outProb alg A) (valF alg) := by
      funext A; ring
    rw [this, integral_sub hcorri hqOi, hcorr, horth, sub_zero]
  have hindint : ∫ A, ind A ∂gaussMat n = (gaussMat n (goodSet n)ᶜ).toReal := by
    simp only [ind]
    rw [integral_indicator_const (1 : ℝ) hBm]
    simp [Measure.real]
  have hrhs : ∫ A, G A ∂gaussMat n =
      ε * ((l1 * E + 1 / l1) / 2) + (l2 * E + (gaussMat n (goodSet n)ᶜ).toReal / l2) / 2 := by
    have i1 : Integrable (fun A => ε * ((l1 * witness A ^ 2 + 1 / l1) / 2)) (gaussMat n) :=
      ((hq2i.const_mul l1).add (integrable_const _)).div_const 2 |>.const_mul ε
    have i2 : Integrable (fun A => (l2 * witness A ^ 2 + ind A / l2) / 2) (gaussMat n) :=
      ((hq2i.const_mul l2).add (hind.div_const l2)).div_const 2
    show ∫ A, (ε * ((l1 * witness A ^ 2 + 1 / l1) / 2) + (l2 * witness A ^ 2 + ind A / l2) / 2)
      ∂gaussMat n = _
    rw [integral_add i1 i2, integral_const_mul, integral_div, integral_div,
      integral_add (hq2i.const_mul l1) (integrable_const _),
      integral_add (hq2i.const_mul l2) (hind.div_const l2), integral_const_mul,
      integral_const_mul, integral_const, integral_div, hindint]
    simp [hE, Measure.real]
  rw [hlhs, hrhs, abs_div, abs_neg, abs_of_pos hFpos, abs_of_pos (by positivity)] at hint
  have hμB := hC n (by omega)
  have hlt2 := numerics F E (gaussMat n (goodSet n)ᶜ).toReal C ε n hFpos hn4r hnC hEle hμB hε0
    (eps_bound n r hn4 hr)
  simp only [hl1, hl2] at hint
  linarith
end QMatVecLB.CO2.Main
open QMatVecLB.ConvexOpt QMatVecLB.CO2 QMatVecLB.CO2.Main in
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∀ k : ℕ, 1 ≤ k → ∀ (W : Type) [Fintype W] (t : ℕ)
        (alg : QueryAlg (FunQuery n k) W (RVec n) t),
      (∀ f : RVec n → ℝ, FunctionClass n f →
        (2/3 : ℝ) ≤ alg.prob (funPhase (unitBall n) f) (optimizerSuccess f)) →
      c * (n : ℝ) / Real.log n ≤ (t : ℝ) := by
  obtain ⟨hGm, C, hC⟩ := good_tail
  refine ⟨1 / 202, by norm_num, max 4 (⌈8 * (1 + |C|)⌉₊), le_trans (by norm_num) (le_max_left _ _),
    ?_⟩
  intro n hn k _ W _ t alg halg
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hnC : 8 * (1 + |C|) ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
  haveI : NeZero n := ⟨by omega⟩
  have hn4r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hnpos : (0 : ℝ) < n := by linarith
  have hlog1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hnpos]
    have := Real.exp_one_lt_d9
    linarith
  set r : ℕ := ⌈60 + 40 * Real.log n⌉₊ with hr
  have hrle : (r : ℝ) ≤ 61 + 40 * Real.log n := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 60 + 40 * Real.log n by positivity)
    linarith
  have hrge : 60 + 40 * Real.log n ≤ (r : ℝ) := Nat.le_ceil _
  have hpow : (19 / 20 : ℝ) ^ r ≤ 1 / (20 * (n : ℝ) ^ 2) := by
    have h1 : (19 / 20 : ℝ) ≤ Real.exp (-(1 / 20)) := by
      have := Real.add_one_le_exp (-(1 / 20 : ℝ)); linarith
    have h2 : (19 / 20 : ℝ) ^ r ≤ Real.exp (-(1 / 20)) ^ r :=
      pow_le_pow_left₀ (by norm_num) h1 r
    rw [← Real.exp_nat_mul] at h2
    have h3 : Real.exp (r * (-(1 / 20))) ≤ Real.exp (-3 - 2 * Real.log n) := by
      apply Real.exp_le_exp.mpr; nlinarith
    have h4 : Real.exp (-3 - 2 * Real.log n) = Real.exp (-3) / (n : ℝ) ^ 2 := by
      have e : Real.exp (2 * Real.log n) = (n : ℝ) ^ 2 := by
        have : (2 : ℝ) * Real.log n = Real.log ((n : ℝ) ^ 2) := by
          rw [Real.log_pow]; norm_num
        rw [this, Real.exp_log (by positivity)]
      rw [Real.exp_sub, e]
    have h5 : Real.exp (-3) ≤ 1 / 20 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have he := Real.exp_one_gt_d9
      have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; norm_num
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) he.le 3]
    calc (19 / 20 : ℝ) ^ r ≤ Real.exp (-3) / (n : ℝ) ^ 2 := by linarith
      _ ≤ (1 / 20) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right h5 (by positivity)
      _ = 1 / (20 * (n : ℝ) ^ 2) := by field_simp
  have hk := key C hC hGm n hn4 hnC k W t alg halg r hpow
  have hkr : (n : ℝ) ≤ 2 * t * r := by exact_mod_cast hk
  have hlogpos : 0 < Real.log n := by linarith
  rw [div_le_iff₀ hlogpos]
  have : (r : ℝ) ≤ 101 * Real.log n := by linarith
  have ht0 : (0 : ℝ) ≤ t := by positivity
  nlinarith
