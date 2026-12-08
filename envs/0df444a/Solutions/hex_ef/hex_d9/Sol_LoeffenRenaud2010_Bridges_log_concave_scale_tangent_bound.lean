-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.log_concave_scale_tangent_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T11:24:40.305319+00:00
-- url     : https://prove2.me/submissions/cce8b0c0-914d-4bcd-be96-50b1e5199480

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Set
set_option autoImplicit false

theorem solution (W : ℝ → ℝ)
    (hp : ∀ a > 0, 0 < W a)
    (hm : MonotoneOn W (Ici 0))
    (hlog : ConcaveOn ℝ (Ioi 0) (fun x => Real.log (W x)))
    (a : ℝ) (ha : 0 < a) (hd : DifferentiableAt ℝ W a) (hda : 0 ≤ deriv W a)
    (y : ℝ) (hy : 0 ≤ y) :
    W y ≤ W a * Real.exp ((deriv W a / W a)*y) := by
  have hp' := hp a ha
  have hs : 0 ≤ deriv W a / W a := div_nonneg hda hp'.le
  by_cases hya : y ≤ a
  · have he : 1 ≤ Real.exp ((deriv W a / W a)*y) :=
      Real.one_le_exp (mul_nonneg hs hy)
    exact (hm hy ha.le hya).trans (by simpa using mul_le_mul_of_nonneg_left he hp'.le)
  · have hay := lt_of_not_ge hya
    have H := hlog.slope_le_of_hasDerivAt ha (ha.trans hay) hay (hd.hasDerivAt.log hp'.ne')
    rw [slope_def_field] at H
    have hlog' := (div_le_iff₀ (sub_pos.mpr hay)).1 H
    have hsub : (deriv W a / W a) * (y - a) ≤ (deriv W a / W a) * y :=
      mul_le_mul_of_nonneg_left (sub_le_self _ ha.le) hs
    have he := Real.exp_le_exp.mpr (show Real.log (W y) ≤
          Real.log (W a) + (deriv W a / W a)*y by linarith)
    simpa [Real.exp_add,Real.exp_log hp',Real.exp_log (hp y (ha.trans hay))] using he
