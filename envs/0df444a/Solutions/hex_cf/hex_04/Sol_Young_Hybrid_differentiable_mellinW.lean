-- Prove2me | solution 1 for Young.Hybrid.differentiable_mellinW
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:45:27.71372+00:00
-- url     : https://prove2.me/submissions/2f15da84-4e70-45ca-8277-5a343ebfa38b

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_f9.hex_48.Thm_Young_Hybrid_w_eq_zero_of_notMem
import Mathlib

/-!
# The Mellin step of Proposition 5.3 (blueprint, stage 7)

For the smooth weight `w` (supported in `(1/4, 2)`), a Dirichlet series `Z(s) = Σ aₙ n^{-s}` with a
simple pole at `s = 1` (`Z = E/(s-1) + F` with `E`, `F` holomorphic on `Re s > 0`) and polynomial
growth on vertical lines, `mellin_shift` gives, for `X > 0` and `0 < ε < 1`,
`Σ aₙ w(n/X) = w̃(1) X E(1) + (1/2π) ∫ w̃(ε + it) X^{ε+it} Z(ε + it) dt`.

The ingredients are the decay `w̃(σ + it) ≪ (1 + |t|)^{-3}` (three integrations by parts,
`norm_mellinW_le`), Mellin inversion on `Re s = 2`, the interchange of sum and integral, and the
contour shift of stage 6. `mellin_shift_zCont` specialises it to `Z_{c,d}` of Lemma 5.1.
-/

open MeasureTheory Set Complex Filter Topology intervalIntegral

namespace Young.Hybrid































































end Young.Hybrid



open MeasureTheory Set Complex Filter Topology intervalIntegral
open Young
open Young.Hybrid

/-- `w̃` is entire. -/
theorem solution (w : YWeight) : Differentiable ℂ (mellinW w) := by
  intro s
  have hc : Continuous fun u : ℝ ↦ (w.w u : ℂ) := continuous_ofReal.comp w.smooth.continuous
  refine mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1) (b := s.re - 1)
    (hc.continuousOn.locallyIntegrableOn measurableSet_Ioi) ?_ (by linarith) ?_ (by linarith)
  · refine (Asymptotics.isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with u hu
    rw [w_eq_zero_of_notMem w (fun h ↦ by linarith [h.2])]; simp
  · refine (Asymptotics.isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with u hu
    rw [w_eq_zero_of_notMem w (fun h ↦ by linarith [h.1, hu.2])]; simp
