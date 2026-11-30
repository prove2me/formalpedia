-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.fellerNonnegativeIIDNormalisedStrongLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:23:36.691494+00:00
-- url     : https://prove2.me/submissions/7685ec9e-93f7-4526-94c8-08ecbe8429e1

import Theorems.hex_dd.hex_82.Thm_Kyprianou_Ch07_Bridges_fellerIntegratedTruncationBounds
import Theorems.hex_f9.hex_30.Thm_DurrettProbability_series_converges_of_summable_variance
import Theorems.hex_be.hex_6b.Thm_Kyprianou_Ch07_Bridges_fellerWeightedCentredAndMeanSums
import Theorems.hex_7e.hex_fe.Thm_Kyprianou_Ch07_Bridges_finiteModificationNormalisedSums
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (W : Nat → Omega → Real) (hm : ∀ n,Measurable (W n))
    (hi : iIndepFun W P) (hId : ∀ n,P.map (W n)=P.map (W 0))
    (hNon : ∀ n w,0 ≤ W n w)
    (a : Nat → Real) (ha : ∀ n,0 < a n) (hMono : Monotone a)
    (hr : Monotone (fun n => a n/((n:Real)+1))) (hat : Tendsto a atTop atTop)
    (hRate : Tendsto (fun n => a n/((n:Real)+1)) atTop atTop)
    (hTail : (∑' n : Nat,P {w | a n < W n w}) < ⊤) :
    ∀ᵐ w ∂P,Tendsto (fun n => (∑ i ∈ Finset.range n,W i w)/a n) atTop (nhds 0) := by
  classical
  let F := P.map (W 0)
  let : IsProbabilityMeasure F := Measure.isProbabilityMeasure_map (hm 0).aemeasurable
  have hF : ∀ᵐ x ∂F,0 ≤ x := by
    change ∀ᵐ x ∂(P.map (W 0)), 0 ≤ x
    exact (ae_map_iff (hm 0).aemeasurable (show MeasurableSet {x : Real | 0 ≤ x} from
      measurableSet_le measurable_const measurable_id)).2 (Eventually.of_forall (hNon 0))
  have hLaw (n : Nat) : F (Ioi (a n))=P {w | a n<W n w} := by
    change P.map (W 0) (Ioi (a n))=P {w | a n < W n w}
    rw [← hId n,Measure.map_apply (hm n) measurableSet_Ioi]
    rfl
  have hFT : (∑' n : Nat,F (Ioi (a n))) < ⊤ := by simpa only [hLaw] using hTail
  obtain ⟨hFirst,hSecond⟩ :=
    Kyprianou.Ch07.Bridges.fellerIntegratedTruncationBounds F a ha hr hat hRate hF hFT
  let f (n : Nat) (x : Real) := if x≤a n then x/a n else 0
  let Y (n : Nat) (w : Omega) := f n (W n w)
  let c (n : Nat) := ∫ w,Y n w ∂P
  let D (n : Nat) (w : Omega) := Y n w-c n
  have hf (n : Nat) : Measurable (f n) :=
    (measurable_id.div_const (a n)).ite (measurableSet_le measurable_id measurable_const)
      measurable_const
  have hY (n : Nat) : Measurable (Y n) := (hf n).comp (hm n)
  have hY0 (n : Nat) (w : Omega) : 0 ≤ Y n w := by
    dsimp [Y,f]; split
    · exact div_nonneg (hNon n w) (ha n).le
    · exact le_rfl
  have hY1 (n : Nat) (w : Omega) : Y n w ≤ 1 := by
    dsimp [Y,f]; split
    · rename_i h
      exact (div_le_one (ha n)).2 h
    · norm_num
  have hInt (n : Nat) : Integrable (Y n) P :=
    (integrable_const (1:Real)).mono' (hY n).aestronglyMeasurable
      (Eventually.of_forall fun w => by rw [Real.norm_eq_abs,abs_of_nonneg (hY0 n w)]; exact hY1 n w)
  have hc (n : Nat) : 0 ≤ c n := integral_nonneg (hY0 n)
  have hc1 (n : Nat) : c n ≤ 1 := by
    calc
      c n ≤ ∫ _ : Omega,(1:Real) ∂P :=
        integral_mono (hInt n) (integrable_const _) (hY1 n)
      _ = 1 := by simp
  have hFirstEq (n : Nat) :
      (∫⁻ x,ENNReal.ofReal (((n:Real)+1)*f n x) ∂F).toReal = ((n:Real)+1)*c n := by
    have hmeas : Measurable (fun x => ENNReal.ofReal (((n:Real)+1)*f n x)) :=
      (measurable_const.mul (hf n)).ennreal_ofReal
    change (∫⁻ x,ENNReal.ofReal (((n:Real)+1)*f n x) ∂(P.map (W 0))).toReal = _
    rw [← hId n,lintegral_map hmeas (hm n),← integral_eq_lintegral_of_nonneg_ae]
    · exact integral_const_mul _ _
    · exact Eventually.of_forall fun w => mul_nonneg (by positivity) (hY0 n w)
    · exact (measurable_const.mul (hY n)).aestronglyMeasurable
  have hcLim : Tendsto (fun n : Nat => ((n:Real)+1)*c n) atTop (nhds 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hFirst
    change Tendsto (fun n : Nat => (∫⁻ x,ENNReal.ofReal (((n:Real)+1)*f n x) ∂F).toReal)
      atTop (nhds (0:ENNReal).toReal) at h
    simpa only [hFirstEq,ENNReal.toReal_zero] using h
  let q (n : Nat) := ∫⁻ x,ENNReal.ofReal ((f n x)^2) ∂F
  have hSq (n : Nat) : (∫ w,(Y n w)^2 ∂P)= (q n).toReal := by
    have hmeas : Measurable (fun x => ENNReal.ofReal ((f n x)^2)) :=
      ((hf n).pow_const 2).ennreal_ofReal
    change _ = (∫⁻ x,ENNReal.ofReal ((f n x)^2) ∂(P.map (W 0))).toReal
    rw [← hId n,lintegral_map hmeas (hm n)]
    exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun w => sq_nonneg (Y n w))
      ((hY n).pow_const 2).aestronglyMeasurable
  have hDmeas (n : Nat) : Measurable (D n) := (hY n).sub_const _
  have hDind : iIndepFun D P :=
    hi.comp (fun n x => f n x-c n) (fun n => (hf n).sub_const _)
  have hDL2 (n : Nat) : MemLp (D n) 2 P := by
    apply MemLp.of_bound (hDmeas n).aestronglyMeasurable 1
    exact Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs,abs_le]
      dsimp [D]
      constructor <;> linarith [hY0 n w,hY1 n w,hc n,hc1 n]
  have hDmean (n : Nat) : (∫ w,D n w ∂P)=0 := by
    dsimp [D]
    rw [integral_sub (hInt n) (integrable_const _)]
    simp [c]
  have hVar : Summable (fun n => variance (D n) P) := by
    apply Summable.of_nonneg_of_le (fun n => variance_nonneg _ _) _ (ENNReal.summable_toReal hSecond.ne)
    intro n
    rw [show D n = fun w => Y n w-c n from rfl,variance_sub_const (hY n).aestronglyMeasurable]
    exact (variance_le_expectation_sq (hY n).aestronglyMeasurable).trans_eq (hSq n)
  have hSer := DurrettProbability.series_converges_of_summable_variance D hDmeas hDind hDL2 hDmean hVar
  have hBC := ae_eventually_notMem (μ:=P) (s:=fun n => {w | a n<W n w}) hTail.ne
  filter_upwards [hSer,hBC] with w hw hbc
  have hh := Kyprianou.Ch07.Bridges.fellerWeightedCentredAndMeanSums a c
    (fun n => D n w) ha hMono hr hat hc hcLim hw
  let T (n : Nat) := if W n w≤a n then W n w else 0
  have he (i : Nat) : a i*(D i w+c i)=T i := by
    dsimp [D,Y,T,f]
    rw [sub_add_cancel]
    split
    · field_simp [ne_of_gt (ha i)]
    · ring
  simp_rw [he] at hh
  exact Kyprianou.Ch07.Bridges.finiteModificationNormalisedSums a
    (fun n => W n w) T hat (hbc.mono fun n hn => by
      change ¬ a n<W n w at hn
      simp [T,le_of_not_gt hn]) hh
