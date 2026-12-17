-- Prove2me | solution 1 for Young.Hybrid.mellinW_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:41:48.238057+00:00
-- url     : https://prove2.me/submissions/0f57bc26-a820-4a2e-b632-3f1cfdadc3fb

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







theorem tsupport_w_subset (w : YWeight) : tsupport w.w ⊆ Icc (1 / 4) 2 :=
  closure_minimal (fun x hx ↦ ⟨(w.supp x hx).1.le, (w.supp x hx).2.le⟩) isClosed_Icc

theorem wDer_eq_zero (w : YWeight) (j : ℕ) {u : ℝ} (hu : u ∉ Icc (1 / 4 : ℝ) 2) :
    wDer w j u = 0 := by
  have h : u ∉ Function.support (iteratedFDeriv ℝ j w.w) :=
    fun h ↦ hu (tsupport_w_subset w (support_iteratedFDeriv_subset j h))
  rw [Function.notMem_support] at h
  simp [wDer, iteratedDeriv_eq_iteratedFDeriv, h]





















































end Young.Hybrid



open MeasureTheory Set Complex Filter Topology intervalIntegral
open Young
open Young.Hybrid

theorem solution (w : YWeight) (s : ℂ) : mellinW w s = mellinI w 0 s := by
  rw [mellinW, mellin, mellinI, intervalIntegral.integral_of_le (by norm_num)]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun x (hx : x ∈ Ioc (1 / 8 : ℝ) 4) ↦ (by linarith [hx.1] : (0 : ℝ) < x))]
  · refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    simp [wDer, smul_eq_mul]
  · intro x hx
    have : x ∉ Icc (1 / 4 : ℝ) 2 := fun h ↦ hx.2 ⟨by linarith [h.1], by linarith [h.2]⟩
    have h0 := wDer_eq_zero w 0 this
    simp only [wDer, iteratedDeriv_zero, ofReal_eq_zero] at h0
    simp [h0]
