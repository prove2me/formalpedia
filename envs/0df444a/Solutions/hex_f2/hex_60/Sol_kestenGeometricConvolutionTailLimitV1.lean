-- Prove2me | solution 1 for kestenGeometricConvolutionTailLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:08:01.233967+00:00
-- url     : https://prove2.me/submissions/5e8d9a70-4efc-445b-a7e4-31d6dd5b3f8a

import Mathlib
import Theorems.hex_64.hex_02.Thm_Kyprianou_Ch07_kestenBoundSubexponentialConvolution
import Theorems.hex_7f.hex_3d.Thm_Kyprianou_Ch07_convolutionPowerOne
import Theorems.hex_98.hex_86.Thm_Kyprianou_Ch07_convolutionPowerProbability
open Filter
open scoped Topology
set_option autoImplicit false

private theorem geometricIndexWeightedTailRatiosV1
    (r B C D : Real) (hr : 0 ≤ r) (hr1 : r < 1)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hrB : r * B < 1)
    (f : Real → Nat → Real)
    (hLimits : ∀ n : Nat, Tendsto (fun x => f x n) atTop (nhds (D * (n:Real))))
    (hDom : ∀ᶠ x : Real in atTop, ∀ n : Nat, |f x n| ≤ C * B^n) :
    Tendsto (fun x : Real => (1-r) * ∑' n : Nat, r^n * f x n) atTop
      (nhds (D * r / (1-r))) := by
  have hs : Summable (fun n : Nat => r^n * (C * B^n)) := by
    have hh := (summable_geometric_of_lt_one (mul_nonneg hr hB) hrB).mul_left C
    refine hh.congr ?_
    intro n
    rw [mul_pow]
    ring
  have hsum : Tendsto (fun x : Real => ∑' n : Nat, r^n * f x n) atTop
      (nhds (∑' n : Nat, r^n * (D * (n:Real)))) := by
    apply tendsto_tsum_of_dominated_convergence hs
      (fun n => (hLimits n).const_mul (r^n))
    filter_upwards [hDom] with x hx
    intro n
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hr n)]
    exact mul_le_mul_of_nonneg_left (hx n) (pow_nonneg hr n)
  have hh := hsum.const_mul (1-r)
  have ht : (∑' n : Nat, r^n * (D * (n:Real))) = D * (r / (1-r)^2) := by
    simp_rw [show ∀ n : Nat, r^n * (D * (n:Real)) = D * ((n:Real) * r^n) by intro n; ring]
    rw [tsum_mul_left]
    congr 1
    exact tsum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs,abs_of_nonneg hr])
  rw [ht] at hh
  convert hh using 2
  field_simp

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution
    (G : Measure Real) [IsProbabilityMeasure G]
    (R : Real → Real) (r D : Real) (hr : 0 < r) (hr1 : r < 1) (hD : 0 < D)
    (hR : ∀ x : Real, 0 < x → 0 < R x)
    (hPos : ∀ x : Real, 0 < x → 0 < G (Ioi x))
    (hG : Tendsto (fun x : Real => (G (Ioi x)).toReal / R x) atTop (nhds D))
    (hConv : ∀ n : Nat, 2 ≤ n → Tendsto (fun x : Real =>
       ((Kyprianou.Ch07.convolutionPower G n) (Ioi x)).toReal /
       ((n : Real) * (G (Ioi x)).toReal)) atTop (nhds (1:Real))) :
    let a (x : Real) (n : Nat) :=
      ((Kyprianou.Ch07.convolutionPower G n) (Ioi x)).toReal / R x
    Tendsto (fun x : Real => (1-r) * ∑' n : Nat, r^n * a x n) atTop
      (nhds (D * r / (1-r))) ∧
    Tendsto (fun x : Real => (1-r) * ∑' n : Nat, r^n * a x (n+1)) atTop
      (nhds (D / (1-r))) := by
  dsimp only
  let a (x : Real) (n : Nat) :=
    ((Kyprianou.Ch07.convolutionPower G n) (Ioi x)).toReal / R x
  have h0 (x : Real) (hx : 0 < x) : a x 0 = 0 := by
    change ((Measure.dirac (0:Real)) (Ioi x)).toReal / R x = 0
    rw [Measure.dirac_apply' _ measurableSet_Ioi]
    simp [not_lt_of_gt hx]
  have hTail (x : Real) (hx : 0 < x) : 0 < (G (Ioi x)).toReal :=
    ENNReal.toReal_pos_iff.mpr ⟨hPos x hx, measure_lt_top _ _⟩
  have hlim (n : Nat) : Tendsto (fun x => a x n) atTop (nhds (D * (n:Real))) := by
    by_cases h : n = 0
    · subst n
      simp only [Nat.cast_zero,mul_zero]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0:Real)] with x hx
      exact (h0 x hx).symm
    by_cases h' : n = 1
    · subst n
      simpa [a,Kyprianou.Ch07.convolutionPowerOne] using hG
    have hh := ((hConv n (by omega)).mul hG).const_mul (n:Real)
    simp only [one_mul,mul_comm (n:Real) D] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:Real)] with x hx
    dsimp [a]
    have hn : (n:Real) ≠ 0 := by exact_mod_cast h
    field_simp [hn,(hTail x hx).ne',(hR x hx).ne']
  let e := (1-r) / (2*r)
  have he : 0 < e := div_pos (sub_pos.mpr hr1) (by positivity)
  have hbr : r*(1+e) < 1 := by
    have h : r*e = (1-r)/2 := by dsimp [e]; field_simp [hr.ne']
    linarith
  obtain ⟨C,hC,hB⟩ := Kyprianou.Ch07.kestenBoundSubexponentialConvolution G hPos hConv e he
  have hEnv : ∀ᶠ x in atTop, ∀ n : Nat, |a x n| ≤ (C*(D+1))*(1+e)^n := by
    filter_upwards [eventually_gt_atTop (0:Real),
      hG.eventually_le_const (show D < D + 1 by linarith)] with x hx hg
    intro n
    by_cases hh : n = 0
    · subst n
      simp only [h0 x hx,abs_zero,pow_zero,mul_one]
      positivity
    have hbb := hB n (by omega) x hx
    have hmul := mul_le_mul hbb hg (div_nonneg ENNReal.toReal_nonneg (hR x hx).le)
      (mul_nonneg hC.le (pow_nonneg (by positivity) _))
    have hdef : a x n = (((Kyprianou.Ch07.convolutionPower G n) (Ioi x)).toReal /
      (G (Ioi x)).toReal) * ((G (Ioi x)).toReal / R x) := by
      dsimp [a]
      field_simp [(hTail x hx).ne',(hR x hx).ne']
    have hp : 0 ≤ a x n := div_nonneg ENNReal.toReal_nonneg (hR x hx).le
    rw [abs_of_nonneg hp,hdef]
    exact hmul.trans_eq (by ring)
  have hC' : 0 ≤ C*(D+1) := by positivity
  have hB' : 0 ≤ 1+e := by positivity
  have hh := geometricIndexWeightedTailRatiosV1 r (1+e) (C*(D+1)) D hr.le hr1
     hB' hC' hbr a hlim hEnv
  refine ⟨hh,?_⟩
  have hdiv := hh.div_const r
  have heq : D*r/(1-r)/r = D/(1-r) := by field_simp [hr.ne']
  rw [heq] at hdiv
  apply hdiv.congr'
  filter_upwards [eventually_gt_atTop (0:Real)] with x hx
  have hSumm (n : Nat) : 0 ≤ r^n * a x n :=
    mul_nonneg (pow_nonneg hr.le _) (div_nonneg ENNReal.toReal_nonneg (hR x hx).le)
  have hBound (n : Nat) : r^n * a x n ≤ r^n * (1 / R x) := by
    haveI := Kyprianou.Ch07.convolutionPowerProbability G n
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr.le _)
    apply div_le_div_of_nonneg_right _ (hR x hx).le
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using (prob_le_one :
      (Kyprianou.Ch07.convolutionPower G n) (Ioi x) ≤ 1))
  have hsum := Summable.of_nonneg_of_le hSumm hBound
    ((summable_geometric_of_lt_one hr.le hr1).mul_right (1 / R x))
  rw [hsum.tsum_eq_zero_add, h0 x hx]
  simp only [mul_zero,zero_add,pow_succ,show ∀ n : Nat, r^n*r*a x (n+1) =
    r*(r^n*a x (n+1)) by intro n; ring,tsum_mul_left]
  change ((1-r) * (r * ∑' n : Nat, r^n*a x (n+1)))/r = (1-r) * (∑' n : Nat, r^n*a x (n+1))
  field_simp [hr.ne']
