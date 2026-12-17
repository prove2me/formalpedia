-- Prove2me | solution 1 for Young.Hybrid.sqrt_mul_inv_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:39:08.186771+00:00
-- url     : https://prove2.me/submissions/6ccfa871-4a1e-4f8b-925c-dd9673d79733

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_9f.hex_8c.Def_Young_Hybrid_DualShift
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# Shifting the dual weight past `s = 1/2` (Theorem 1.5, stage E)

The dual weight `∫_{(-ε)} w̃(s) D(s) x^{s-1}` is moved to `Re s = 1 - ε`. The only pole crossed
is that of `L(2 - 2s, χ₀)` at `s = 1/2`, and since `R(1/2, u) = 1` and `γ_{1/2}(u) = 1` its residue
is `w̃(1/2) (N/x)^{1/2} ∏_{p | M} (1 - 1/p) / 2`: exactly the elementary main term (`dual_shift`).
-/

open Complex MeasureTheory Finset

namespace Young.Hybrid





















end Young.Hybrid



open Complex MeasureTheory Finset
open Young
open Young.Hybrid

theorem solution {N x : ℝ} (hN : 0 < N) (hx : 0 < x) :
    (N * x) ^ (1 / 2 : ℝ) * x⁻¹ = (N / x) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul hN.le, Real.sqrt_div' _ hx.le]
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hxx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  rw [eq_div_iff hs.ne', mul_assoc, mul_assoc, inv_mul_eq_div, ← mul_div_assoc, hxx,
    div_self hx.ne', mul_one]
