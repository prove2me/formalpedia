-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_population_martingale_from_history_reward_identity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T07:19:43.382945+00:00
-- url     : https://prove2.me/submissions/3aedcfba-cac8-4af6-8f32-593a79e847c7

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_5a.hex_3a.Thm_Kyprianou_Ch10_Grey_population_natural_past
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Theorems.hex_c2.hex_45.Thm_AvramDividend_Classical_dyadic_ceiling_time_ge_nnreal
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Theorems.hex_92.hex_b3.Thm_Kyprianou_Ch10_LampertiRepair_capped_joint_population_has_original_past_measurable_version
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false
set_option maxHeartbeats 650000

private theorem actual_population_running_reward_has_adapted_version
    {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω) (hY : HasCadlagPaths Y)
    (x : Time) (H : ℝ × Ω → Mass)
    (hVersion : ∀ᵐ w ∂Y.law x, ∀ s : ℝ, H (s,w) = Y.process s.toNNReal w)
    (K : Mass → ℝ) (hK : Measurable K) :
    ∃ J : Time → Ω → ℝ,
      (∀ r : Time, @Measurable Ω ℝ (naturalPast Y r) inferInstance (J r)) ∧
      (∀ᵐ w ∂Y.law x, ∀ r : Time,
        J r w = ∫ s in (0:ℝ)..(r:ℝ), K (H (s,w))) := by
  classical
  obtain ⟨Hc,hHc,hV⟩ := Kyprianou.Ch10.LampertiRepair.capped_joint_population_has_original_past_measurable_version Y hY x
  let J (r : Time) (w : Ω) := ∫ t in (0:ℝ)..(r:ℝ), K (Hc r (t,w))
  refine ⟨J, ?_, ?_⟩
  · intro r
    letI : MeasurableSpace Ω := @naturalPast Ω m Y r
    have hZ : Measurable (fun p : ℝ × Ω => K (Hc r p)) := hK.comp (hHc r)
    have hF : Measurable (fun w : Ω => ∫ t in Ioc (0:ℝ) (r:ℝ), K (Hc r (t,w))) :=
      (hZ.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc (0:ℝ) (r:ℝ)))).measurable
    simpa [J,intervalIntegral.integral_of_le (NNReal.coe_nonneg r)] using hF
  · filter_upwards [hVersion, hV] with w hw hc
    intro r
    change (∫ t in (0:ℝ)..(r:ℝ), K (Hc r (t,w))) = _
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg r),
      intervalIntegral.integral_of_le (NNReal.coe_nonneg r)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have htr : t.toNNReal ≤ r := Real.toNNReal_le_iff_le_coe.mpr ht.2
    change K (Hc r (t,w)) = K (H (t,w))
    rw [hw t,hc r t,min_eq_left htr]


theorem solution
    {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hY : HasCadlagPaths Y) (x : Time)
    (E K : Mass → ℝ) (hE : Continuous E) (hk : Measurable K)
    (B C : ℝ) (hB : ∀ z, ‖E z‖ ≤ B) (hC : ∀ z, ‖K z‖ ≤ C)
    (H : ℝ × Ω → Mass) (hH : Measurable H)
    (hV : ∀ᵐ w ∂Y.law x, ∀ s : ℝ, H (s,w) = Y.process s.toNNReal w)
    (hI : ∀ (a b : Time), a ≤ b →
      ∀ A : Set Ω, MeasurableSet[naturalPast Y a] A →
      (∫ w in A, E (Y.process b w) ∂Y.law x) -
        (∫ w in A, E (Y.process a w) ∂Y.law x) =
        ∫ w in A, (∫ t in (a : ℝ)..(b : ℝ), K (H (t,w))) ∂Y.law x) :
    ∃ (F : Filtration Time m) (M : Time → Ω → ℝ),
      (∀ a, F a = naturalPast Y a) ∧ Martingale M F (Y.law x) ∧
      (∀ᵐ w ∂Y.law x, ∀ a : Time,
        M a w = E (Y.process a w) - ∫ t in (0 : ℝ)..(a : ℝ), K (H (t,w))) ∧
      (∀ᵐ w ∂Y.law x, ∀ a : Time, ContinuousWithinAt (fun t => M t w) (Ici a) a) ∧
      (∀ (a T : Time), a ≤ T → ∀ w, ‖M a w‖ ≤ B + C * T) := by
  obtain ⟨J,hJ,hJV⟩ := actual_population_running_reward_has_adapted_version Y hY x H hV K hk
  let P := Y.law x
  letI : IsProbabilityMeasure P := Y.probability x
  have hp := Kyprianou.Ch10.Grey.population_natural_past Y
  let F : Filtration Time m := ⟨naturalPast Y, hp.1, hp.2.1⟩
  let M (t : Time) (w : Ω) : ℝ := E (Y.process t w) - J t w
  have hC0 : 0 ≤ C := (norm_nonneg (K 0)).trans (hC 0)
  have hEad (t : Time) : Measurable[F t] (fun w => E (Y.process t w)) :=
    hE.measurable.comp (hp.2.2 t t le_rfl)
  have hMad : StronglyAdapted F M := fun t =>
    ((hEad t).sub (hJ t)).stronglyMeasurable
  have hMbound_ae (t : Time) : ∀ᵐ w ∂P, ‖M t w‖ ≤ B + C * (t : ℝ) := by
    filter_upwards [hJV] with w hw
    change ‖E (Y.process t w) - J t w‖ ≤ _
    rw [hw t]
    calc
      _ ≤ ‖E (Y.process t w)‖ + ‖∫ r in (0:ℝ)..(t:ℝ), K (H (r,w))‖ := norm_sub_le _ _
      _ ≤ B + C * (t:ℝ) := by
        apply add_le_add (hB _)
        simpa [abs_of_nonneg (NNReal.coe_nonneg t), mul_comm] using
          (intervalIntegral.norm_integral_le_of_norm_le_const
            (a := 0) (b := (t:ℝ)) (f := fun r => K (H (r,w))) (fun r _ => hC _))
  have hMint (t : Time) : Integrable (M t) P :=
    Integrable.of_bound ((hMad t).mono (F.le t)).aestronglyMeasurable _ (hMbound_ae t)
  have hEint (t : Time) : Integrable (fun w => E (Y.process t w)) P :=
    Integrable.of_bound ((hEad t).mono (F.le t) le_rfl).aestronglyMeasurable B
      (Filter.Eventually.of_forall (fun _ => hB _))
  have hJint (t : Time) : Integrable (J t) P := by
    have := (hEint t).sub (hMint t)
    convert this using 1
    funext w
    change J t w = E (Y.process t w) - (E (Y.process t w) - J t w)
    ring
  have hIntegrable (w : Ω) (a b : ℝ) :
      IntervalIntegrable (fun t => K (H (t,w))) volume a b := by
    have hme : Measurable (fun t => K (H (t,w))) := hk.comp (hH.comp (measurable_id.prodMk measurable_const))
    apply IntegrableOn.intervalIntegrable
    letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (uIcc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_uIcc.measure_lt_top⟩
    exact Integrable.of_bound hme.aestronglyMeasurable C (Filter.Eventually.of_forall (fun _ => hC _))
  have hSet (a b : Time) (hab : a ≤ b) (A : Set Ω) (hA : MeasurableSet[F a] A) :
      ∫ w in A, M a w ∂P = ∫ w in A, M b w ∂P := by
    have hJdiff : (fun w => J b w - J a w) =ᵐ[P.restrict A]
        (fun w => ∫ t in (a:ℝ)..(b:ℝ), K (H (t,w))) := by
      filter_upwards [ae_restrict_of_ae hJV] with w hw
      rw [hw a,hw b]
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (hIntegrable w 0 a) (hIntegrable w a b)]
    have hi := hI a b hab A hA
    rw [← integral_congr_ae hJdiff, integral_sub (hJint b).integrableOn (hJint a).integrableOn] at hi
    change ∫ w in A, (E (Y.process a w) - J a w) ∂P =
      ∫ w in A, (E (Y.process b w) - J b w) ∂P
    rw [integral_sub (hEint a).integrableOn (hJint a).integrableOn,
      integral_sub (hEint b).integrableOn (hJint b).integrableOn]
    linarith
  have hM : Martingale M F P := by
    refine ⟨hMad, fun a b hab => ?_⟩
    exact (ae_eq_condExp_of_forall_setIntegral_eq (F.le a) (hMint b)
      (fun _ _ _ => (hMint a).integrableOn) (fun A hA _ => hSet a b hab A hA)
      (hMad a).aestronglyMeasurable).symm
  -- Clip the values off the common full-measure event, keeping strong adaptation.
  let M' (t : Time) (w : Ω) := max (-(B+C*t)) (min (B+C*t) (M t w))
  have hM'eq : ∀ᵐ w ∂P, ∀ t, M' t w = M t w := by
    filter_upwards [hJV] with w hw
    intro t
    have hN : ‖M t w‖ ≤ B+C*t := by
      change ‖E (Y.process t w) - J t w‖ ≤ _
      rw [hw t]
      have hN' := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := (t:ℝ)) (f := fun r => K (H (r,w))) (fun r _ => hC _)
      rw [sub_zero,abs_of_nonneg (NNReal.coe_nonneg t)] at hN'
      exact (norm_sub_le _ _).trans (add_le_add (hB _) (by simpa [mul_comm] using hN'))
    have hN'' := abs_le.mp (by simpa only [Real.norm_eq_abs] using hN)
    change max (-(B+C*t)) (min (B+C*t) (M t w)) = M t w
    rw [min_eq_right hN''.2,max_eq_right hN''.1]
  have hM'ad : StronglyAdapted F M' := by
    intro t
    change StronglyMeasurable[F t] (fun w => max (-(B+C*t)) (min (B+C*t) (M t w)))
    exact (measurable_const.max (measurable_const.min (hMad t).measurable)).stronglyMeasurable
  refine ⟨F,M',fun _ => rfl,hM.congr hM'ad (fun t => hM'eq.mono (fun w h => (h t).symm)),?_,?_,?_⟩
  · filter_upwards [hJV,hM'eq] with w hw hw'
    intro t
    rw [hw' t]
    exact congrArg (E (Y.process t w) - ·) (hw t)
  · filter_upwards [hY x,hJV,hM'eq] with w hw hj he
    intro t
    have hJc := intervalIntegral.continuous_primitive (hIntegrable w) 0
    have hJG : Continuous (fun t : Time => ∫ r in (0:ℝ)..(t:ℝ), K (H (r,w))) :=
      hJc.comp NNReal.continuous_coe
    have hCG : ContinuousWithinAt (fun t : Time => E (Y.process t w)) (Ici t) t :=
      hE.continuousAt.comp_continuousWithinAt (hw.1 t)
    have e : (fun a : Time => M' a w) =
        (fun a => E (Y.process a w)) - (fun a : Time => ∫ r in (0:ℝ)..(a:ℝ), K (H (r,w))) := by
      funext a
      change M' a w = E (Y.process a w) - _
      rw [he a]
      exact congrArg (E (Y.process a w) - ·) (hj a)
    rw [e]
    exact hCG.sub hJG.continuousWithinAt
  · intro a T ha w
    have hbase : 0 ≤ B := (norm_nonneg (E 0)).trans (hB 0)
    have hband : 0 ≤ B+C*a := add_nonneg hbase (mul_nonneg hC0 NNReal.zero_le_coe)
    have hmax : |M' a w| ≤ B+C*a := by
      rw [abs_le]
      exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
    rw [Real.norm_eq_abs]
    exact hmax.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ha) hC0))
