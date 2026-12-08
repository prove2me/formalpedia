-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.barrier_base_global_primitive_expansion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:58:42.856489+00:00
-- url     : https://prove2.me/submissions/356e4857-c4cf-4c9e-8364-71e4f416e737

import Theorems.hex_8a.hex_44.Thm_LoeffenRenaud2010_Bridges_barrier_base_expansion_derivative
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (q m S K : ℝ)
    (hC : ContinuousOn W (Ici 0)) (hneg : ∀ x < 0, W x = 0) :
    LoeffenRenaud2010.base W q m S K = fun x =>
      S+K*x+ (S*q-K*m)*LoeffenRenaud2010.integratedScale W x +
        (K*q)*(∫ y in (0 : ℝ)..x, LoeffenRenaud2010.integratedScale W y) := by
  let I := LoeffenRenaud2010.integratedScale W
  have hz (v : ℝ → ℝ) (hv : ∀ x < 0, v x = 0) (x : ℝ) (hx : x ≤ 0) :
      ∫ y in (0 : ℝ)..x, v y = 0 := by
    rw [intervalIntegral.integral_of_ge hx,integral_Ioc_eq_integral_Ioo]
    have hzero : (∫ y in Ioo x (0 : ℝ), v y) = (∫ y in Ioo x (0 : ℝ), (0 : ℝ)) :=
      setIntegral_congr_fun measurableSet_Ioo (fun y hy => hv y hy.2)
    simp [hzero]
  have hI0 (x : ℝ) (hx : x < 0) : I x = 0 := hz W hneg x hx.le
  funext x
  by_cases hx : 0 ≤ x
  · rw [(LoeffenRenaud2010.Bridges.barrier_base_expansion_derivative W q m S K hC).1 x hx]
    ring
  · have hx' := lt_of_not_ge hx
    rw [LoeffenRenaud2010.base,if_pos hx']
    change S+K*x = S+K*x+(S*q-K*m)*I x+(K*q)*(∫ y in (0 : ℝ)..x,I y)
    rw [hI0 x hx',hz I hI0 x hx'.le]
    ring
