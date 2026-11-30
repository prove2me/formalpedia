-- Prove2me | solution 1 for DeepMDP.local_representation_quality
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:12:27.419129+00:00
-- url     : https://prove2.me/submissions/518d89d9-44f6-4b54-9894-5462b859bebf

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
    (ξ : Measure S) (hξ : IsStationary P (liftPolicy πb φ) ξ)
    (s₁ s₂ : S) (h₁ : 0 < ξ {s₁}) (h₂ : 0 < ξ {s₂}) :
    ENNReal.ofReal |vValue R P γ (liftPolicy πb φ) s₁ - vValue R P γ (liftPolicy πb φ) s₂| ≤
      (KV : ℝ≥0∞) * edist (φ s₁) (φ s₂) +
        (rewardLossLocal (stateActionDist ξ (liftPolicy πb φ)) R Rb φ +
          ENNReal.ofReal γ * (KV : ℝ≥0∞) * transLossLocal (stateActionDist ξ (liftPolicy πb φ)) P Pb φ) /
          ENNReal.ofReal (1 - γ) * ((ξ {s₁})⁻¹ + (ξ {s₂})⁻¹) := by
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
  let π := liftPolicy πb φ
  haveI : IsMarkovKernel π := inferInstanceAs (IsMarkovKernel (πb.comap φ Measurable.of_discrete))
  haveI (b : A) : IsMarkovKernel (P b) := hM.2.1 b
  haveI (b : A) : IsMarkovKernel (Pb b) := hMb.2.1 b
  haveI : IsProbabilityMeasure ξ := hξ.1
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure ξ
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨B, hB, intV, bell⟩ := originalFacts π s a
  obtain ⟨Bb, hBb, intW, bellb⟩ := latentFacts πb (φ s) a
  let V := vValue R P γ π
  let W := vValue Rb Pb γ πb
  let E := fun t => edist (V t) (W (φ t))
  let err := fun z : S × A => edist (qValue R P γ π z.1 z.2) (qValue Rb Pb γ πb (φ z.1) z.2)
  let ρ := stateActionDist ξ π
  let T : S × A → Measure S := fun z => P z.2 z.1
  have invariant : ρ.bind T = ξ := by
    apply Measure.ext_of_singleton
    intro t
    rw [Measure.bind_apply (measurableSet_singleton _) Measurable.of_discrete.aemeasurable, hξ.2 t]
    change (∫⁻ z, T z {t} ∂ξ.compProd π) = _
    rw [Measure.lintegral_compProd Measurable.of_discrete]
    apply lintegral_congr
    intro x
    rw [lintegral_fintype]
    simp only [T, π, mul_comm]
  let D := ∫⁻ z, err z ∂ρ
  have Dfin : D ≠ ⊤ := by
    haveI : IsProbabilityMeasure ρ := inferInstanceAs (IsProbabilityMeasure (ξ.compProd π))
    apply ne_top_of_le_ne_top (b := ENNReal.ofReal (B+Bb)) ENNReal.ofReal_ne_top
    calc
      D ≤ ∫⁻ _, ENNReal.ofReal (B+Bb) ∂ρ := lintegral_mono fun z => by
        unfold err
        rw [edist_dist, Real.dist_eq]
        exact ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (add_le_add (hB _ _) (hBb _ _)))
      _ = _ := by simp
  have actionAvg (t : S) : E t ≤ ∫⁻ b, err (t,b) ∂π t := by
    rw [lintegral_fintype]
    unfold E V W vValue
    rw [edist_dist, Real.dist_eq]
    change ENNReal.ofReal |(∑ b, (π t {b}).toReal * _) - ∑ b, (π t {b}).toReal * _| ≤ _
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    refine (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)]
    apply Finset.sum_le_sum
    intro b _
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top _ _), mul_comm]
    simp only [err, edist_dist, Real.dist_eq, le_refl]
  have mean : (∫⁻ t, E t ∂ξ) ≤ D := by
    change _ ≤ ∫⁻ z, err z ∂ξ.compProd π
    rw [Measure.lintegral_compProd Measurable.of_discrete]
    exact lintegral_mono actionAvg
  let r := fun z : S × A => ENNReal.ofReal |R z.1 z.2 - Rb (φ z.1) z.2|
  let w := fun z : S × A => wasserstein (embedTrans P φ z.1 z.2) (Pb z.2 (φ z.1))
  let g := ENNReal.ofReal γ
  let k : ℝ≥0∞ := KV
  have step (z : S × A) : err z ≤ r z + (g*k) * w z + g * ∫⁻ t, E t ∂T z := by
    obtain ⟨t,b⟩ := z
    let μ := embedTrans P φ t b
    let ν := Pb b (φ t)
    haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable
    have mapW : (∫ x, W x ∂μ) = ∫ u, W (φ u) ∂P b t :=
      integral_map Measurable.of_discrete.aemeasurable (intW μ).1
    have intComp : Integrable (fun u => W (φ u)) (P b t) := (intW μ).comp_measurable Measurable.of_discrete
    have next : edist (∫ u, V u ∂P b t) (∫ x, W x ∂μ) ≤ ∫⁻ u, E u ∂P b t := by
      rw [mapW, edist_eq_enorm_sub, ← integral_sub (intV (P b t)) intComp]
      exact enorm_integral_le_lintegral_enorm _
    have total := (edist_triangle (∫ u, V u ∂P b t) (∫ x, W x ∂μ) (∫ x, W x ∂ν)).trans
      (add_le_add next (transport μ ν W hπ.1 (intW μ) (intW ν)))
    unfold err
    rw [bell, bellb]
    refine (edist_add_add_le _ _ _ _).trans ?_
    change edist (R t b) (Rb (φ t) b) + edist (γ * ∫ u, V u ∂P b t) (γ * ∫ x, W x ∂ν) ≤ _
    rw [edist_dist (γ * _) _, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hM.1.1,
      ENNReal.ofReal_mul hM.1.1, ← Real.dist_eq, ← edist_dist]
    refine (add_le_add le_rfl (mul_le_mul_right total _)).trans_eq ?_
    rw [edist_dist (R t b) _, Real.dist_eq]
    change r (t,b) + g * ((∫⁻ u, E u ∂P b t) + k * w (t,b)) = _
    rw [mul_add, ← mul_assoc]
    ac_rfl
  let L := rewardLossLocal ρ R Rb φ + g*k*transLossLocal ρ P Pb φ
  have absorb : D ≤ L + g*D := by
    refine (lintegral_mono (μ := ρ) step).trans ?_
    rw [lintegral_add_left Measurable.of_discrete, lintegral_add_left Measurable.of_discrete,
      lintegral_const_mul' _ _ (by finiteness : g*k ≠ ⊤),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← Measure.lintegral_bind Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
      invariant]
    exact add_le_add le_rfl (mul_le_mul_right mean _)
  have dBound : D ≤ L / ENNReal.ofReal (1-γ) := by
    apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (sub_pos.mpr hM.1.2)).ne')
      (Or.inl ENNReal.ofReal_ne_top)).2
    change D * ENNReal.ofReal (1-γ) ≤ L
    rw [ENNReal.ofReal_sub _ hM.1.1, ENNReal.ofReal_one, mul_comm,
      ENNReal.sub_mul (by simp [Dfin]), one_mul]
    exact tsub_le_iff_right.mpr absorb
  have atom (t : S) : E t * ξ {t} ≤ ∫⁻ x, E x ∂ξ := by
    rw [← lintegral_singleton E t]
    exact setLIntegral_le_lintegral _ _
  let I := ∫⁻ x, E x ∂ξ
  have each (t : S) (ht : 0 < ξ {t}) : E t ≤ I * (ξ {t})⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (ENNReal.le_div_iff_mul_le (Or.inl ht.ne') (Or.inl (measure_ne_top _ _))).2 (atom t)
  have tri : edist (V s₁) (V s₂) ≤ (KV : ℝ≥0∞) * edist (φ s₁) (φ s₂) +
      I * ((ξ {s₁})⁻¹ + (ξ {s₂})⁻¹) := by
    calc
      _ ≤ _ := edist_triangle4 (V s₁) ((fun t => W (φ t)) s₁) ((fun t => W (φ t)) s₂) (V s₂)
      _ ≤ I * (ξ {s₁})⁻¹ + (KV : ℝ≥0∞) * edist (φ s₁) (φ s₂) + I * (ξ {s₂})⁻¹ :=
        add_le_add (add_le_add (each _ h₁) (hπ.1 _ _)) (by rw [edist_comm]; exact each _ h₂)
      _ = _ := by rw [mul_add]; ac_rfl
  rw [← Real.dist_eq, ← edist_dist]
  exact tri.trans (add_le_add_right (mul_le_mul_left (mean.trans dBound) _) _)

end DeepMDP
