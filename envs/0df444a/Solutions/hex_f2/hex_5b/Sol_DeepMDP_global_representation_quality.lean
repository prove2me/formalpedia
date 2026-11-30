-- Prove2me | solution 1 for DeepMDP.global_representation_quality
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:10:19.065336+00:00
-- url     : https://prove2.me/submissions/04ad6a52-821f-4139-914d-b89214b7aac6

import Mathlib
import Definitions.hex_f5.hex_88.Def_DeepMDP_Basic

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace DeepMDP

theorem _root_.solution {S Sb A : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S] [Countable S]
    [MetricSpace Sb] [MeasurableSpace Sb] [BorelSpace Sb]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (R : S → A → ℝ) (P : A → Kernel S S) (Rb : Sb → A → ℝ) (Pb : A → Kernel Sb Sb) (γ : ℝ)
    (φ : S → Sb) (hM : IsMDP R P γ) (hMb : IsMDP Rb Pb γ)
    (KRb KPb : ℝ≥0) (hLip : IsLipschitzMDP Rb Pb KRb KPb) (hA1 : γ * (KPb : ℝ) < 1)
    (πb : Kernel Sb A) [IsMarkovKernel πb] (KV : ℝ≥0) (hπ : IsLipschitzValued Rb Pb γ πb KV)
    (s₁ s₂ : S) (a : A) :
    ENNReal.ofReal |qValue R P γ (liftPolicy πb φ) s₁ a - qValue R P γ (liftPolicy πb φ) s₂ a| ≤
      (KV : ℝ≥0∞) * edist (φ s₁) (φ s₂) +
        2 * ((rewardLossGlobal R Rb φ + ENNReal.ofReal γ * (KV : ℝ≥0∞) * transLossGlobal P Pb φ) /
          ENNReal.ofReal (1 - γ)) := by
  classical
  have weightsS (π : Kernel S A) [IsMarkovKernel π] (x : S) :
      ∑ a : A, (π x {a}).toReal = 1 := by
    simp [← measureReal_def]
  have avgS {π : Kernel S A} [IsMarkovKernel π] (x : S) (v : A → ℝ) (C : ℝ)
      (hv : ∀ a, |v a| ≤ C) : |∑ a, (π x {a}).toReal * v a| ≤ C := by
    calc
      _ ≤ ∑ a : A, |(π x {a}).toReal * v a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : A, (π x {a}).toReal * C := by
        apply Finset.sum_le_sum
        intro a _
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hv a) ENNReal.toReal_nonneg
      _ = C := by rw [← Finset.sum_mul, weightsS, one_mul]
  have originalFacts (π : Kernel S A) [IsMarkovKernel π] (x : S) (a : A) :
      ∃ B : ℝ, (∀ y b, |qValue R P γ π y b| ≤ B) ∧
        (∀ (μ : Measure S) [IsFiniteMeasure μ], Integrable (vValue R P γ π) μ) ∧
        (∀ y b, qValue R P γ π y b =
          R y b + γ * ∫ t, vValue R P γ π t ∂P b y) := by
    obtain ⟨C, hC⟩ := hM.2.2.2
    have hC0 := (abs_nonneg _).trans (hC x a)
    let Q := evalIter R P γ π
    let V := fun n y => ∑ b, (π y {b}).toReal * Q n y b
    haveI (b : A) : IsMarkovKernel (P b) := hM.2.1 b
    have meas (n : ℕ) (b : A) : Measurable fun y => Q n y b := by
      induction n generalizing b with
      | zero => exact measurable_const
      | succ n ih =>
        have h : Measurable (V n) := Finset.measurable_sum _ fun i _ =>
          ((π.measurable_coe (measurableSet_singleton i)).ennreal_toReal).mul (ih i)
        exact (hM.2.2.1 b).add (measurable_const.mul (h.stronglyMeasurable.integral_kernel.measurable))
    have vmeas (n : ℕ) : Measurable (V n) := Finset.measurable_sum _ fun i _ =>
      ((π.measurable_coe (measurableSet_singleton i)).ennreal_toReal).mul (meas n i)
    let B := C / (1 - γ)
    have B0 : 0 ≤ B := div_nonneg hC0 (sub_pos.mpr hM.1.2).le
    have eqB : C + γ * B = B := by
      dsimp [B]
      field_simp [ne_of_gt (sub_pos.mpr hM.1.2)]
      <;> ring
    have bound (n : ℕ) (y : S) (b : A) : |Q n y b| ≤ B := by
      induction n generalizing y b with
      | zero => simpa [Q, evalIter] using B0
      | succ n ih =>
        have h : |∫ t, V n t ∂P b y| ≤ B := by
          simpa using norm_integral_le_of_norm_le_const (μ := P b y) (f := V n)
            (ae_of_all _ fun t => avgS (π := π) t _ B (ih t))
        change |R y b + γ * _| ≤ B
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hM.1.1, ← eqB]
        exact add_le_add (hC y b) (mul_le_mul_of_nonneg_left h hM.1.1)
    have intV (n : ℕ) (y : S) (b : A) : Integrable (V n) (P b y) :=
      Integrable.of_bound (vmeas n).aestronglyMeasurable B
        (ae_of_all _ fun t => avgS (π := π) t _ B (bound n t))
    have inc (n : ℕ) (y : S) (b : A) : |Q n y b - Q (n+1) y b| ≤ C * γ^n := by
      induction n generalizing y b with
      | zero => simpa [Q, evalIter] using hC y b
      | succ n ih =>
        have hv (t : S) : |V n t - V (n+1) t| ≤ C * γ^n := by
          simpa only [V, mul_sub, Finset.sum_sub_distrib] using
            avgS (π := π) t (fun b => Q n t b - Q (n+1) t b) _ (ih t)
        have h : |∫ t, V n t - V (n+1) t ∂P b y| ≤ C * γ^n := by
          simpa using norm_integral_le_of_norm_le_const (μ := P b y)
            (f := fun t => V n t - V (n+1) t) (ae_of_all _ hv)
        change |(R y b + γ * ∫ t, V n t ∂P b y) - (R y b + γ * ∫ t, V (n+1) t ∂P b y)| ≤ _
        rw [add_sub_add_left_eq_sub, ← mul_sub, ← integral_sub (intV n y b) (intV (n+1) y b),
          abs_mul, abs_of_nonneg hM.1.1, pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left h hM.1.1]
    have conv (y : S) (b : A) : Tendsto (fun n => Q n y b) atTop (nhds (qValue R P γ π y b)) :=
      (cauchySeq_of_le_geometric (f := fun n => Q n y b) γ C hM.1.2
        (fun n => by simpa only [Real.dist_eq] using inc n y b)).tendsto_limUnder
    have qbound (y : S) (b : A) : |qValue R P γ π y b| ≤ B :=
      le_of_tendsto (conv y b).abs (Eventually.of_forall fun n => bound n y b)
    have vc (y : S) : Tendsto (fun n => V n y) atTop (nhds (vValue R P γ π y)) :=
      tendsto_finsetSum _ fun b _ => tendsto_const_nhds.mul (conv y b)
    refine ⟨B, qbound, ?_, ?_⟩
    · intro μ hμ
      exact Integrable.of_bound (measurable_of_tendsto_metrizable vmeas
        (tendsto_pi_nhds.mpr vc)).aestronglyMeasurable B (ae_of_all _ fun t =>
          avgS (π := π) t _ B (qbound t))
    · intro y b
      have hint := tendsto_integral_of_dominated_convergence (μ := P b y)
        (F := V) (f := vValue R P γ π) (fun _ => B)
        (fun n => (vmeas n).aestronglyMeasurable) (integrable_const _)
        (fun n => ae_of_all _ fun t => avgS (π := π) t _ B (bound n t)) (ae_of_all _ vc)
      exact tendsto_nhds_unique ((conv y b).comp (tendsto_add_atTop_nat 1))
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hint))
  have weightsSb (π : Kernel Sb A) [IsMarkovKernel π] (x : Sb) :
      ∑ a : A, (π x {a}).toReal = 1 := by
    simp [← measureReal_def]
  have avgSb {π : Kernel Sb A} [IsMarkovKernel π] (x : Sb) (v : A → ℝ) (C : ℝ)
      (hv : ∀ a, |v a| ≤ C) : |∑ a, (π x {a}).toReal * v a| ≤ C := by
    calc
      _ ≤ ∑ a : A, |(π x {a}).toReal * v a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : A, (π x {a}).toReal * C := by
        apply Finset.sum_le_sum
        intro a _
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hv a) ENNReal.toReal_nonneg
      _ = C := by rw [← Finset.sum_mul, weightsSb, one_mul]
  have latentFacts (π : Kernel Sb A) [IsMarkovKernel π] (x : Sb) (a : A) :
      ∃ B : ℝ, (∀ y b, |qValue Rb Pb γ π y b| ≤ B) ∧
        (∀ (μ : Measure Sb) [IsFiniteMeasure μ], Integrable (vValue Rb Pb γ π) μ) ∧
        (∀ y b, qValue Rb Pb γ π y b =
          Rb y b + γ * ∫ t, vValue Rb Pb γ π t ∂Pb b y) := by
    obtain ⟨C, hC⟩ := hMb.2.2.2
    have hC0 := (abs_nonneg _).trans (hC x a)
    let Q := evalIter Rb Pb γ π
    let V := fun n y => ∑ b, (π y {b}).toReal * Q n y b
    haveI (b : A) : IsMarkovKernel (Pb b) := hMb.2.1 b
    have meas (n : ℕ) (b : A) : Measurable fun y => Q n y b := by
      induction n generalizing b with
      | zero => exact measurable_const
      | succ n ih =>
        have h : Measurable (V n) := Finset.measurable_sum _ fun i _ =>
          ((π.measurable_coe (measurableSet_singleton i)).ennreal_toReal).mul (ih i)
        exact (hMb.2.2.1 b).add (measurable_const.mul (h.stronglyMeasurable.integral_kernel.measurable))
    have vmeas (n : ℕ) : Measurable (V n) := Finset.measurable_sum _ fun i _ =>
      ((π.measurable_coe (measurableSet_singleton i)).ennreal_toReal).mul (meas n i)
    let B := C / (1 - γ)
    have B0 : 0 ≤ B := div_nonneg hC0 (sub_pos.mpr hMb.1.2).le
    have eqB : C + γ * B = B := by
      dsimp [B]
      field_simp [ne_of_gt (sub_pos.mpr hMb.1.2)]
      <;> ring
    have bound (n : ℕ) (y : Sb) (b : A) : |Q n y b| ≤ B := by
      induction n generalizing y b with
      | zero => simpa [Q, evalIter] using B0
      | succ n ih =>
        have h : |∫ t, V n t ∂Pb b y| ≤ B := by
          simpa using norm_integral_le_of_norm_le_const (μ := Pb b y) (f := V n)
            (ae_of_all _ fun t => avgSb (π := π) t _ B (ih t))
        change |Rb y b + γ * _| ≤ B
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hMb.1.1, ← eqB]
        exact add_le_add (hC y b) (mul_le_mul_of_nonneg_left h hMb.1.1)
    have intV (n : ℕ) (y : Sb) (b : A) : Integrable (V n) (Pb b y) :=
      Integrable.of_bound (vmeas n).aestronglyMeasurable B
        (ae_of_all _ fun t => avgSb (π := π) t _ B (bound n t))
    have inc (n : ℕ) (y : Sb) (b : A) : |Q n y b - Q (n+1) y b| ≤ C * γ^n := by
      induction n generalizing y b with
      | zero => simpa [Q, evalIter] using hC y b
      | succ n ih =>
        have hv (t : Sb) : |V n t - V (n+1) t| ≤ C * γ^n := by
          simpa only [V, mul_sub, Finset.sum_sub_distrib] using
            avgSb (π := π) t (fun b => Q n t b - Q (n+1) t b) _ (ih t)
        have h : |∫ t, V n t - V (n+1) t ∂Pb b y| ≤ C * γ^n := by
          simpa using norm_integral_le_of_norm_le_const (μ := Pb b y)
            (f := fun t => V n t - V (n+1) t) (ae_of_all _ hv)
        change |(Rb y b + γ * ∫ t, V n t ∂Pb b y) - (Rb y b + γ * ∫ t, V (n+1) t ∂Pb b y)| ≤ _
        rw [add_sub_add_left_eq_sub, ← mul_sub, ← integral_sub (intV n y b) (intV (n+1) y b),
          abs_mul, abs_of_nonneg hMb.1.1, pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left h hMb.1.1]
    have conv (y : Sb) (b : A) : Tendsto (fun n => Q n y b) atTop (nhds (qValue Rb Pb γ π y b)) :=
      (cauchySeq_of_le_geometric (f := fun n => Q n y b) γ C hMb.1.2
        (fun n => by simpa only [Real.dist_eq] using inc n y b)).tendsto_limUnder
    have qbound (y : Sb) (b : A) : |qValue Rb Pb γ π y b| ≤ B :=
      le_of_tendsto (conv y b).abs (Eventually.of_forall fun n => bound n y b)
    have vc (y : Sb) : Tendsto (fun n => V n y) atTop (nhds (vValue Rb Pb γ π y)) :=
      tendsto_finsetSum _ fun b _ => tendsto_const_nhds.mul (conv y b)
    refine ⟨B, qbound, ?_, ?_⟩
    · intro μ hμ
      exact Integrable.of_bound (measurable_of_tendsto_metrizable vmeas
        (tendsto_pi_nhds.mpr vc)).aestronglyMeasurable B (ae_of_all _ fun t =>
          avgSb (π := π) t _ B (qbound t))
    · intro y b
      have hint := tendsto_integral_of_dominated_convergence (μ := Pb b y)
        (F := V) (f := vValue Rb Pb γ π) (fun _ => B)
        (fun n => (vmeas n).aestronglyMeasurable) (integrable_const _)
        (fun n => ae_of_all _ fun t => avgSb (π := π) t _ B (bound n t)) (ae_of_all _ vc)
      exact tendsto_nhds_unique ((conv y b).comp (tendsto_add_atTop_nat 1))
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hint))
  have transport (μ ν : Measure Sb) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (f : Sb → ℝ) (hf : LipschitzWith KV f) (hμ : Integrable f μ) (hν : Integrable f ν) :
      edist (∫ x, f x ∂μ) (∫ x, f x ∂ν) ≤ KV * wasserstein μ ν := by
    have along (c : Measure (Sb × Sb)) (hc : IsCoupling μ ν c) :
        edist (∫ x, f x ∂μ) (∫ x, f x ∂ν) ≤
          (KV : ℝ≥0∞) * ∫⁻ z, edist z.1 z.2 ∂c := by
      rw [← hc.1] at hμ ⊢
      rw [← hc.2] at hν ⊢
      rw [integral_map measurable_fst.aemeasurable hμ.1,
        integral_map measurable_snd.aemeasurable hν.1, edist_eq_enorm_sub,
        ← integral_sub (f := fun z : Sb × Sb => f z.1) (g := fun z : Sb × Sb => f z.2) (hμ.comp_measurable measurable_fst) (hν.comp_measurable measurable_snd),
        ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      exact (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun z =>
        (by simpa only [← edist_eq_enorm_sub] using hf z.1 z.2))
    by_cases hK : (KV : ℝ≥0∞) = 0
    · simpa only [hK, zero_mul] using along (μ.prod ν) ⟨Measure.fst_prod, Measure.snd_prod⟩
    · unfold wasserstein transportCost
      rw [ENNReal.mul_iInf_of_ne hK ENNReal.coe_ne_top]
      apply le_iInf
      intro c
      rw [ENNReal.mul_iInf_of_ne hK ENNReal.coe_ne_top]
      exact le_iInf (along c)
  let U := (rewardLossGlobal R Rb φ + ENNReal.ofReal γ * (KV : ℝ≥0∞) * transLossGlobal P Pb φ) / ENNReal.ofReal (1 - γ)
  have single (s : S) : edist (qValue R P γ (liftPolicy πb φ) s a) (qValue Rb Pb γ πb (φ s) a) ≤ U := by
    rw [edist_dist, Real.dist_eq]
    let π := liftPolicy πb φ
    haveI : IsMarkovKernel π := inferInstanceAs (IsMarkovKernel (πb.comap φ Measurable.of_discrete))
    haveI (b : A) : IsMarkovKernel (P b) := hM.2.1 b
    haveI (b : A) : IsMarkovKernel (Pb b) := hMb.2.1 b
    obtain ⟨B, hB, intV, bell⟩ := originalFacts π s a
    obtain ⟨Bb, hBb, intW, bellb⟩ := latentFacts πb (φ s) a
    let V := vValue R P γ π
    let W := vValue Rb Pb γ πb
    let q := qValue R P γ π
    let qb := qValue Rb Pb γ πb
    let err := fun z : S × A => |q z.1 z.2 - qb (φ z.1) z.2|
    let D := ⨆ z, err z
    have bounded : BddAbove (Set.range err) := by
      refine ⟨B + Bb, Set.forall_mem_range.mpr fun z => ?_⟩
      exact (abs_sub _ _).trans (add_le_add (hB _ _) (hBb _ _))
    have point (t : S) (b : A) : |q t b - qb (φ t) b| ≤ D := le_ciSup bounded (t,b)
    have avgErr (t : S) : |V t - W (φ t)| ≤ D := by
      simpa only [V, W, vValue, π, liftPolicy, Kernel.comap_apply, mul_sub, Finset.sum_sub_distrib, q, qb]
        using avgSb (π := πb) (φ t) (fun b => q t b - qb (φ t) b) D (point t)
    let L := rewardLossGlobal R Rb φ + ENNReal.ofReal γ * (KV : ℝ≥0∞) * (transLossGlobal P Pb φ)
    change ENNReal.ofReal (err (s,a)) ≤ L / ENNReal.ofReal (1 - γ)
    by_cases htop : L = ⊤
    · simp [htop, ENNReal.top_div_of_ne_top]
    have oneStep (t : S) (b : A) : err (t,b) ≤ L.toReal + γ * D := by
      let μ := embedTrans P φ t b
      let ν := Pb b (φ t)
      haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable
      have mismatch : edist (∫ x, W x ∂μ) (∫ x, W x ∂ν) ≤ (KV : ℝ≥0∞) * (wasserstein μ ν) := transport μ ν W hπ.1 (intW μ) (intW ν)
      have hre : ENNReal.ofReal |R t b - Rb (φ t) b| ≤ rewardLossGlobal R Rb φ :=
        le_iSup₂_of_le t b le_rfl
      have hdist : (wasserstein μ ν) ≤ (transLossGlobal P Pb φ) := le_iSup₂_of_le t b le_rfl
      have residual : |R t b - Rb (φ t) b| + γ * |(∫ x, W x ∂μ) - ∫ x, W x ∂ν| ≤ L.toReal := by
        apply (ENNReal.ofReal_le_iff_le_toReal htop).mp
        rw [ENNReal.ofReal_add (abs_nonneg _) (mul_nonneg hM.1.1 (abs_nonneg _)),
          ENNReal.ofReal_mul hM.1.1, ← Real.dist_eq (∫ x, W x ∂μ) (∫ x, W x ∂ν), ← edist_dist (∫ x, W x ∂μ) (∫ x, W x ∂ν)]
        unfold L
        rw [mul_assoc]
        exact add_le_add hre (mul_le_mul_right (mismatch.trans (mul_le_mul_right hdist _)) _)
      have mapW : (∫ x, W x ∂μ) = ∫ u, W (φ u) ∂P b t :=
        integral_map Measurable.of_discrete.aemeasurable (intW μ).1
      have intComp : Integrable (fun u => W (φ u)) (P b t) := (intW μ).comp_measurable Measurable.of_discrete
      have next : |(∫ u, V u ∂P b t) - ∫ u, W (φ u) ∂P b t| ≤ D := by
        rw [← integral_sub (intV (P b t)) intComp]
        simpa using norm_integral_le_of_norm_le_const (μ := P b t)
          (f := fun u => V u - W (φ u)) (ae_of_all _ avgErr)
      change |qValue R P γ π t b - qValue Rb Pb γ πb (φ t) b| ≤ _
      rw [bell, bellb]
      change |(R t b + γ * ∫ u, V u ∂P b t) - (Rb (φ t) b + γ * ∫ x, W x ∂ν)| ≤ _
      have total := abs_sub_le (∫ u, V u ∂P b t) (∫ u, W (φ u) ∂P b t) (∫ x, W x ∂ν)
      rw [mapW] at residual
      calc
        _ = |(R t b - Rb (φ t) b) + γ * ((∫ u, V u ∂P b t) - ∫ x, W x ∂ν)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ L.toReal + γ * D := by
          rw [abs_mul, abs_of_nonneg hM.1.1]
          linarith [mul_le_mul_of_nonneg_left (total.trans (add_le_add_left next _)) hM.1.1]
    haveI : Nonempty S := ⟨s⟩
    have self : D ≤ L.toReal + γ * D := ciSup_le fun z => oneStep z.1 z.2
    have final : err (s,a) ≤ L.toReal / (1 - γ) := by
      apply (point s a).trans
      apply (le_div_iff₀ (sub_pos.mpr hM.1.2)).2
      linarith
    have h := ENNReal.ofReal_le_ofReal final
    rwa [ENNReal.ofReal_div_of_pos (sub_pos.mpr hM.1.2), ENNReal.ofReal_toReal htop] at h
  let Q := fun t => qValue R P γ (liftPolicy πb φ) t a
  let B := fun t => qValue Rb Pb γ πb (φ t) a
  have tri : edist (Q s₁) (Q s₂) ≤ edist (Q s₁) (B s₁) +
      (KV : ℝ≥0∞) * edist (φ s₁) (φ s₂) + edist (Q s₂) (B s₂) := by
    calc
      _ ≤ _ := edist_triangle4 (Q s₁) (B s₁) (B s₂) (Q s₂)
      _ ≤ _ := by
        rw [edist_comm (B s₂)]
        exact add_le_add_left (add_le_add_right (hπ.2 a (φ s₁) (φ s₂)) _) _
  rw [← Real.dist_eq, ← edist_dist]
  refine tri.trans ((add_le_add (add_le_add (single s₁) le_rfl) (single s₂)).trans_eq ?_)
  change U + _ + U = _ + 2 * U
  rw [two_mul]
  ac_rfl

end DeepMDP
