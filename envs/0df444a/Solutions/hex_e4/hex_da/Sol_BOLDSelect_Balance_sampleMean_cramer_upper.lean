-- Prove2me | solution 1 for BOLDSelect.Balance.sampleMean_cramer_upper
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:24:27.877606+00:00
-- url     : https://prove2.me/submissions/43e3c703-209c-43a3-81d2-753915a8cb2a

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma ge5_lintegral_sum {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (s : Finset (Fin M × ℕ)) (c : Fin M × ℕ → ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ p ∈ s, c p * W p.1 p.2 ω)) ∂P =
      ∏ p ∈ s, ∫⁻ w, ENNReal.ofReal (Real.exp (c p * w)) ∂(F p.1) := by
  have hind : iIndepFun (fun p : Fin M × ℕ => fun ω =>
      ENNReal.ofReal (Real.exp (c p * W p.1 p.2 ω))) P :=
    hW.indep.comp (fun p w => ENNReal.ofReal (Real.exp (c p * w)))
      (fun p => by fun_prop)
  have hmeas : ∀ p : Fin M × ℕ, Measurable (fun ω =>
      ENNReal.ofReal (Real.exp (c p * W p.1 p.2 ω))) := fun p => by
    have := hW.meas p.1 p.2; fun_prop
  have h1 : ∀ ω, ENNReal.ofReal (Real.exp (∑ p ∈ s, c p * W p.1 p.2 ω)) =
      ∏ p ∈ s, ENNReal.ofReal (Real.exp (c p * W p.1 p.2 ω)) := by
    intro ω
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]
  simp_rw [h1]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun s _ hind hmeas]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← hW.law p.1 p.2, lintegral_map (by fun_prop) (hW.meas p.1 p.2)]

lemma ge5_jensen (F : Measure ℝ) [IsProbabilityMeasure F] (hint : Integrable id F) (p : ℝ)
    (hmean : ∫ t, t ∂F = p) (l : ℝ) :
    ((l * p : ℝ) : EReal) ≤ BellWilliams2001.ThresholdPolicy.logMGF F id l := by
  unfold BellWilliams2001.ThresholdPolicy.logMGF
  have hf : Integrable (fun t : ℝ => Real.exp (l * p) * (1 + l * (t - p))) F := by
    have h1 : Integrable (fun t : ℝ => t) F := hint
    exact ((integrable_const 1).add ((h1.sub (integrable_const p)).const_mul l)).const_mul _
  have hval : ∫ t, Real.exp (l * p) * (1 + l * (t - p)) ∂F = Real.exp (l * p) := by
    have h1 : Integrable (fun t : ℝ => t) F := hint
    rw [integral_const_mul]
    have e : ∫ a, (1 + l * (a - p)) ∂F = ∫ a, ((1 - l * p) + l * a) ∂F := by
      congr 1; ext a; ring
    rw [e, integral_add (integrable_const _) (h1.const_mul l), integral_const, integral_const_mul,
      hmean]
    simp
  have hle : ENNReal.ofReal (Real.exp (l * p)) ≤
      ∫⁻ t, ENNReal.ofReal (Real.exp (l * id t)) ∂F := by
    rcases eq_top_or_lt_top (∫⁻ t, ENNReal.ofReal (Real.exp (l * id t)) ∂F) with h | h
    · rw [h]; exact le_top
    have hnn : (0 : ℝ → ℝ) ≤ᵐ[F] fun t => Real.exp (l * id t) :=
      Filter.Eventually.of_forall fun t => (Real.exp_pos _).le
    have hI : Integrable (fun t => Real.exp (l * id t)) F :=
      ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal hnn).2 h⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hI hnn]
    apply ENNReal.ofReal_le_ofReal
    rw [← hval]
    refine integral_mono hf hI fun t => ?_
    have := Real.add_one_le_exp (l * (t - p))
    have hexp : Real.exp (l * id t) = Real.exp (l * p) * Real.exp (l * (t - p)) := by
      rw [← Real.exp_add]; simp only [id]; ring_nf
    simp only
    rw [hexp]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have := ENNReal.log_monotone hle
  rwa [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at this

/-- One Chernoff step: if `l (∑_{k<m} W_k - m u) ≥ 0` on `S` then
`log P(S) ≤ -m l u + m Ψ(l)`. -/
lemma ge5_step {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (x : Fin M) (m : ℕ) (u l : ℝ) (S : Set Ω) (hSm : MeasurableSet S)
    (hS : ∀ ω ∈ S, 0 ≤ l * (∑ k ∈ Finset.range m, W x k ω - m * u)) :
    ENNReal.log (P S) ≤ ((-(m : ℝ) * (l * u) : ℝ) : EReal) +
      (m : EReal) * BellWilliams2001.ThresholdPolicy.logMGF (F x) id l := by
  have hmom : ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ p ∈ (Finset.range m).map
      (Function.Embedding.sectR x ℕ), l * W p.1 p.2 ω)) ∂P =
      (∫⁻ w, ENNReal.ofReal (Real.exp (l * w)) ∂(F x)) ^ m := by
    rw [ge5_lintegral_sum P F W hW, Finset.prod_map]
    simp only [Function.Embedding.sectR_apply, Finset.prod_const, Finset.card_range]
  have hsum : ∀ ω, ∑ p ∈ (Finset.range m).map (Function.Embedding.sectR x ℕ), l * W p.1 p.2 ω =
      l * ∑ k ∈ Finset.range m, W x k ω := by
    intro ω
    rw [Finset.sum_map, ← Finset.mul_sum]
    simp only [Function.Embedding.sectR_apply]
  simp_rw [hsum] at hmom
  have hmark : P S ≤ ENNReal.ofReal (Real.exp (-(m : ℝ) * (l * u))) *
      ∫⁻ ω, ENNReal.ofReal (Real.exp (l * ∑ k ∈ Finset.range m, W x k ω)) ∂P := by
    rw [← lintegral_const_mul _ (by have := hW.meas; fun_prop), ← lintegral_indicator_one hSm]
    refine lintegral_mono fun ω => ?_
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω, Pi.one_apply,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.one_le_exp_iff]
      have := hS ω hω
      nlinarith
    · rw [Set.indicator_of_notMem hω]; exact zero_le
  rw [hmom] at hmark
  have := ENNReal.log_monotone hmark
  rw [ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
    ENNReal.log_pow] at this
  simpa [BellWilliams2001.ThresholdPolicy.logMGF] using this

lemma ge5_aux (L Ψl : EReal) (c : ℝ) (m : ℕ) (hm : 0 < m)
    (hL : L ≤ ((-(m : ℝ) * c : ℝ) : EReal) + (m : EReal) * Ψl) :
    ((c : ℝ) : EReal) - Ψl ≤ (((1 : ℝ) / m : ℝ) : EReal) * (-L) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hinv : (0 : ℝ) < 1 / m := by positivity
  induction Ψl using EReal.rec with
  | bot =>
    have hmb : (m : EReal) * ⊥ = ⊥ := by
      rw [show (m : EReal) = ((m : ℝ) : EReal) by rfl]; exact EReal.coe_mul_bot_of_pos hm'
    rw [hmb, EReal.add_bot, le_bot_iff] at hL
    rw [hL, EReal.neg_bot, EReal.coe_mul_top_of_pos hinv]; exact le_top
  | top => rw [EReal.sub_top]; exact bot_le
  | coe ψ =>
    induction L using EReal.rec with
    | bot => rw [EReal.neg_bot, EReal.coe_mul_top_of_pos hinv]; exact le_top
    | top =>
      exfalso
      have : (m : EReal) * (ψ : EReal) = ((m * ψ : ℝ) : EReal) := by
        rw [EReal.coe_mul]; rfl
      rw [this, ← EReal.coe_add] at hL
      exact absurd hL (not_le.2 (EReal.coe_lt_top _))
    | coe r =>
      have : (m : EReal) * (ψ : EReal) = ((m * ψ : ℝ) : EReal) := by
        rw [EReal.coe_mul]; rfl
      rw [this, ← EReal.coe_add] at hL
      have hL' : r ≤ -(m : ℝ) * c + m * ψ := by exact_mod_cast hL
      rw [← EReal.coe_sub, ← EReal.coe_neg, ← EReal.coe_mul]
      have : c - ψ ≤ 1 / m * -r := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hm']
        nlinarith
      exact_mod_cast this

lemma ge5_finish (L I : EReal) (m : ℕ) (hm : 0 < m)
    (hI : I ≤ (((1 : ℝ) / m : ℝ) : EReal) * (-L)) : L ≤ -((m : EReal) * I) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  apply EReal.le_neg_of_le_neg
  have h0 : (0 : EReal) ≤ (m : EReal) := by exact_mod_cast hm'.le
  calc (m : EReal) * I ≤ (m : EReal) * ((((1 : ℝ) / m : ℝ) : EReal) * (-L)) :=
        mul_le_mul_of_nonneg_left hI h0
    _ = -L := by
        rw [← mul_assoc, show (m : EReal) = ((m : ℝ) : EReal) by rfl, ← EReal.coe_mul,
          mul_one_div_cancel hm'.ne', EReal.coe_one, one_mul]

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Fam : Fin M → ℝ → Measure ℝ) (μ : Fin M → ℝ)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W) (x : Fin M)
    (hP : IsProbabilityMeasure (Fam x (μ x))) (hint : Integrable id (Fam x (μ x)))
    (hmean : ∫ t, t ∂(Fam x (μ x)) = μ x) (m : ℕ) (hm : 0 < m) (u : ℝ) :
    (u ≤ μ x → ENNReal.log (P {ω | (∑ k ∈ Finset.range m, W x k ω) / m ≤ u}) ≤
        -((m : EReal) * rateI Fam x u (μ x))) ∧
      (μ x ≤ u → ENNReal.log (P {ω | u ≤ (∑ k ∈ Finset.range m, W x k ω) / m}) ≤
        -((m : EReal) * rateI Fam x u (μ x))) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmeas : ∀ k, Measurable (W x k) := fun k => hW.meas x k
  have hinv : (0 : ℝ) < 1 / m := by positivity
  have hL0 : ∀ S : Set Ω, 0 ≤ (((1 : ℝ) / m : ℝ) : EReal) * -ENNReal.log (P S) := by
    intro S
    have : ENNReal.log (P S) ≤ 0 := by
      rw [← ENNReal.log_one]; exact ENNReal.log_monotone prob_le_one
    exact EReal.mul_nonneg (by exact_mod_cast hinv.le) (EReal.neg_nonneg.2 this)
  constructor
  · intro hu
    set S := {ω | (∑ k ∈ Finset.range m, W x k ω) / m ≤ u} with hS
    have hSm : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
    apply ge5_finish _ _ m hm
    unfold rateI BellWilliams2001.ThresholdPolicy.legendre
    refine iSup_le fun l => ?_
    rcases le_or_gt l 0 with hl | hl
    · refine ge5_aux _ _ _ m hm (ge5_step P _ W hW x m u l S hSm fun ω hω => ?_)
      have h1 : (∑ k ∈ Finset.range m, W x k ω) / m ≤ u := hω
      rw [div_le_iff₀ hm'] at h1
      nlinarith
    · refine le_trans ?_ (hL0 S)
      refine (EReal.sub_le_sub le_rfl (ge5_jensen _ hint _ hmean l)).trans ?_
      rw [← EReal.coe_sub]
      exact_mod_cast (by nlinarith : l * u - l * μ x ≤ 0)
  · intro hu
    set S := {ω | u ≤ (∑ k ∈ Finset.range m, W x k ω) / m} with hS
    have hSm : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
    apply ge5_finish _ _ m hm
    unfold rateI BellWilliams2001.ThresholdPolicy.legendre
    refine iSup_le fun l => ?_
    rcases le_or_gt 0 l with hl | hl
    · refine ge5_aux _ _ _ m hm (ge5_step P _ W hW x m u l S hSm fun ω hω => ?_)
      have h1 : u ≤ (∑ k ∈ Finset.range m, W x k ω) / m := hω
      rw [le_div_iff₀ hm'] at h1
      nlinarith
    · refine le_trans ?_ (hL0 S)
      refine (EReal.sub_le_sub le_rfl (ge5_jensen _ hint _ hmean l)).trans ?_
      rw [← EReal.coe_sub]
      exact_mod_cast (by nlinarith : l * u - l * μ x ≤ 0)


