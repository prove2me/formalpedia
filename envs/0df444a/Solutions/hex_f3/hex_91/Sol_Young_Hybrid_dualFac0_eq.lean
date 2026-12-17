-- Prove2me | solution 1 for Young.Hybrid.dualFac0_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:46:26.414974+00:00
-- url     : https://prove2.me/submissions/a79a9c6d-18f7-4061-8c76-a2f1641b4001

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_26.hex_2b.Def_Young_Hybrid_DualMobius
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

set_option maxHeartbeats 1600000

/-!
# Möbius expansion of the Euler factors in the dual (Theorem 1.5, stage E)

`E(w) = ∏_{p | M} (1 - χ*(p) p^{-w}) = Σ_{t ⊆ {p | M}} (∏_{p ∈ t} -χ*(p)) g_t^{-w}`, `g_t = ∏_{p ∈ t} p`.
Expanding the numerator `E(s - iu) E'(s + iu)` of `R(s, u)` writes the dual factor `D` as a finite
combination of the numerator-free factors `D₀` at the shifted lengths `N / (g₁ g₂)`
(`dualFac_expand`). This is Young's `g`-variable, which lets each piece be truncated at its own
dual length.
-/

open Complex MeasureTheory Finset

namespace Young.Hybrid































end Young.Hybrid



set_option maxHeartbeats 1600000
open Complex MeasureTheory Finset
open Young
open Young.Hybrid

theorem solution {q M : ℕ} [NeZero M] (χs : DirichletCharacter ℂ q) (u N : ℝ) (s : ℂ) :
    dualFac0 q M χs u N s = dualFacH q M (H0 M χs u) u N s := by
  unfold dualFac0 dualFacH H0; rw [div_eq_mul_inv]; ring
