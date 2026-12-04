-- Prove2me | solution 1 for bivariateSubordinatorEventuallyCappedHeightGridHasExponentialMomentV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T06:20:06.923464+00:00
-- url     : https://prove2.me/submissions/bb14d306-3965-4912-93fd-9e50ae566d66

import Theorems.hex_cc.hex_f7.Thm_eventualCappedFactorisationsGiveExponentialMomentV1
import Theorems.hex_9e.hex_16.Thm_nonnegativeBivariateSubordinatorRealPairStationaryIndependentV1
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
set_option autoImplicit false

private theorem finiteIidExponentialSumFactorisationV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (n : ℕ) (Z : Fin n → Omega → ℝ) (W : Omega → ℝ)
    (hZ : ∀ i, Measurable (Z i)) (hI : iIndepFun Z P) (hLaw : ∀ i, IdentDistrib (Z i) W P P)
    (g : ℝ → ℝ) (hg : Measurable g) :
    (∫ w, Real.exp (∑ i : Fin n, g (Z i w)) ∂P) =
      (∫ w, Real.exp (g (W w)) ∂P)^n := by
  let E (x : ℝ) := Real.exp (g x)
  have hE : Measurable E := Real.continuous_exp.measurable.comp hg
  have hp := hI.integral_fun_prod_comp (f := fun _ => E)
    (fun i => (hZ i).aemeasurable) (fun i => hE.aestronglyMeasurable)
  have hEq (i : Fin n) : (∫ w, E (Z i w) ∂P) = (∫ w, E (W w) ∂P) :=
    ((hLaw i).comp hE).integral_eq
  simp_rw [hEq] at hp
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hp
  simpa only [E,Real.exp_sum] using hp

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (Z : NNReal → Ω → NNReal × NNReal) (hZ : Kyprianou.Ch06.IsBivariateSubordinator Q Z)
    (hZ0 : ∀ w, Z 0 w = (0,0))
    (T : NNReal) (_hT : 0 < T) (C : ℝ) (hC : 0 ≤ C)
    (hCap : ∀ᵐ w ∂Q, ∀ᶠ n : ℕ in atTop, ∀ i < n+1,
       ((Z (((i+1:ℕ):NNReal)*(T/((n+1:ℕ):NNReal))) w).2:ℝ) -
         ((Z ((i:NNReal)*(T/((n+1:ℕ):NNReal))) w).2:ℝ) ≤ C) :
    Integrable (fun w => Real.exp ((Z T w).2:ℝ)) Q := by
  classical
  let R (t : NNReal) (w : Ω) : ℝ × ℝ := ((Z t w).1,(Z t w).2)
  let Y (t : NNReal) (w : Ω) := (R t w).2
  have hmR (t : NNReal) : Measurable (R t) :=
    (NNReal.continuous_coe.measurable.comp (hZ.1 t).fst).prodMk
      (NNReal.continuous_coe.measurable.comp (hZ.1 t).snd)
  have hmY (t : NNReal) : Measurable (Y t) := (hmR t).snd
  obtain ⟨hStat,hInd⟩ := nonnegativeBivariateSubordinatorRealPairStationaryIndependentV1 Q Z hZ
  let h (n : ℕ) := T/((n+1:ℕ):NNReal)
  let g (n i : ℕ) : NNReal := (i:NNReal)*h n
  let N (n : ℕ) := n+1
  let D (n : ℕ) (i : Fin (N n)) (w : Ω) := Y (g n (i.val+1)) w - Y (g n i.val) w
  let W (n : ℕ) := Y (h n)
  let A (n : ℕ) (w : Ω) := ∑ i : Fin (N n), min (D n i w) C
  have hEnd (n : ℕ) : g n (N n) = T := by
    dsimp [g,h,N]
    rw [mul_comm,div_mul_cancel₀ _ (by positivity)]
  have hGm (n : ℕ) : Monotone (g n) :=
    fun _ _ hij => mul_le_mul_of_nonneg_right (by exact_mod_cast hij) zero_le
  have hD (n : ℕ) (i : Fin (N n)) : Measurable (D n i) := (hmY _).sub (hmY _)
  have hA (n : ℕ) : Measurable (A n) :=
    Finset.measurable_sum _ (fun i _ => (hD n i).min measurable_const)
  have hDI (n : ℕ) : iIndepFun (D n) Q := by
    let ts (i : Fin (N n+1)) := g n i.val
    have ht : Monotone ts := fun _ _ hle => hGm n hle
    change iIndepFun (fun i : Fin (N n) =>
      (Prod.snd : ℝ × ℝ → ℝ) ∘ (fun w => R (ts i.succ) w-R (ts i.castSucc) w)) Q
    exact (hInd (N n) ts ht).comp (fun _ => Prod.snd) (fun _ => measurable_snd)
  have hDS (n : ℕ) (i : Fin (N n)) : IdentDistrib (D n i) (W n) Q Q := by
    have hStep : g n (i.val+1) = g n i.val+h n := by
      unfold g
      push_cast
      ring
    have hs := hStat (g n i.val) (h n)
    have hm : Measurable (fun w => R (g n i.val+h n) w-R (g n i.val) w) :=
      ((hmR _).fst.sub (hmR _).fst).prodMk ((hmR _).snd.sub (hmR _).snd)
    change Q.map (fun w => R (g n i.val+h n) w-R (g n i.val) w) = Q.map (R (h n)) at hs
    have he := congrArg (Measure.map (Prod.snd : ℝ × ℝ → ℝ)) hs
    rw [Measure.map_map measurable_snd hm, Measure.map_map measurable_snd (hmR _)] at he
    refine ⟨(hD n i).aemeasurable,(hmY _).aemeasurable,?_⟩
    dsimp only [D]
    rw [hStep]
    exact he
  have hSum (n : ℕ) (w : Ω) : (∑ i : Fin (N n), D n i w) = Y T w := by
    let f (i : ℕ) := Y (g n (i+1)) w-Y (g n i) w
    change (∑ i : Fin (N n), f i.val) = _
    rw [Fin.sum_univ_eq_sum_range,
      show (∑ i ∈ Finset.range (N n), f i) = Y (g n (N n)) w-Y (g n 0) w from
        Finset.sum_range_sub (fun i => Y (g n i) w) (N n),hEnd,show g n 0=0 by simp [g]]
    simp [Y,R,hZ0]
  have hAE : ∀ᵐ w ∂Q, ∀ᶠ n in atTop, A n w = Y T w := by
    filter_upwards [hCap] with w hw
    filter_upwards [hw] with n hn
    have he (i : Fin (N n)) : min (D n i w) C = D n i w := min_eq_left (hn i.val i.isLt)
    change (∑ i : Fin (N n), min (D n i w) C) = _
    simp_rw [he]
    exact hSum n w
  have hLapPos : 0 < ∫ w, Real.exp (-Y T w) ∂Q := by
    have hi : Integrable (fun w => Real.exp (-Y T w)) Q := by
      apply (integrable_const (1:ℝ)).mono'
        (Real.continuous_exp.measurable.comp (hmY T).neg).aestronglyMeasurable
      apply Eventually.of_forall
      intro w
      change ‖Real.exp (-Y T w)‖ ≤ 1
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (NNReal.coe_nonneg _))
    apply (integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) hi).mpr
    rw [show Function.support (fun w => Real.exp (-Y T w)) = univ from by
      ext w
      simp [Function.mem_support,Real.exp_ne_zero]]
    simp
  refine eventualCappedFactorisationsGiveExponentialMomentV1 Q (Y T) (hmY T) C hC W A
    (fun n => hmY (h n)) hA
    (fun _ _ => NNReal.coe_nonneg _) hAE hLapPos ?_ ?_
  · intro n
    have hh := finiteIidExponentialSumFactorisationV1 Q (N n) (D n) (W n) (hD n)
      (hDI n) (hDS n) (fun x => -x) measurable_neg
    change (∫ w, Real.exp (-W n w) ∂Q)^(N n) = _
    rw [← hh]
    apply integral_congr_ae
    exact Eventually.of_forall fun w => by
      change Real.exp (∑ i : Fin (N n), -D n i w) = Real.exp (-Y T w)
      rw [Finset.sum_neg_distrib,hSum]
  · intro n
    refine ⟨?_,finiteIidExponentialSumFactorisationV1 Q (N n) (D n) (W n) (hD n)
      (hDI n) (hDS n) (fun x => min x C) (measurable_id.min measurable_const)⟩
    apply (integrable_const (Real.exp ((N n:ℝ)*C))).mono'
      (Real.continuous_exp.measurable.comp (hA n)).aestronglyMeasurable
    apply Eventually.of_forall
    intro w
    change ‖Real.exp (A n w)‖ ≤ _
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    change (∑ i : Fin (N n), min (D n i w) C) ≤ _
    calc
      _ ≤ ∑ _ : Fin (N n), C := Finset.sum_le_sum fun _ _ => min_le_right _ _
      _ = _ := by simp [nsmul_eq_mul]
