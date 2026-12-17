-- Prove2me | solution 1 for Young.Hybrid.eulerFac_expand
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:45:25.764211+00:00
-- url     : https://prove2.me/submissions/edf5b091-78c0-4f3f-9024-b82756a34b4f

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
import Theorems.hex_4d.hex_3b.Thm_Young_Hybrid_natMul_cpow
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



theorem natCast_prod_cpow (t : Finset ℕ) (w : ℂ) :
    ∏ p ∈ t, (p : ℂ) ^ w = ((primeProd t : ℕ) : ℂ) ^ w := by
  unfold primeProd
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [prod_insert ha, prod_insert ha, ih, natMul_cpow]



























end Young.Hybrid



set_option maxHeartbeats 1600000
open Complex MeasureTheory Finset
open Young
open Young.Hybrid

theorem solution {q : ℕ} (M : ℕ) (χs : DirichletCharacter ℂ q) (w : ℂ) :
    eulerFac M χs w = ∑ t ∈ M.primeFactors.powerset,
      (∏ p ∈ t, -χs p) * ((primeProd t : ℕ) : ℂ) ^ (-w) := by
  unfold eulerFac
  have h := prod_add (fun p : ℕ ↦ -χs p * (p : ℂ) ^ (-w)) (fun _ ↦ (1 : ℂ)) M.primeFactors
  simp only [prod_const_one, mul_one] at h
  rw [show (∏ p ∈ M.primeFactors, (1 - χs p * (p : ℂ) ^ (-w))) =
      ∏ p ∈ M.primeFactors, (-χs p * (p : ℂ) ^ (-w) + 1) from
    prod_congr rfl fun p _ ↦ by ring, h]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [prod_mul_distrib, natCast_prod_cpow]
