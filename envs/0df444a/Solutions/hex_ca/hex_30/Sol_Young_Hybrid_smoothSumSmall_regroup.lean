-- Prove2me | solution 1 for Young.Hybrid.smoothSumSmall_regroup
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:11:02.323698+00:00
-- url     : https://prove2.me/submissions/c19178e2-7e6f-42e5-ae5b-fd49c169b7b2

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_11.hex_b9.Thm_Young_Hybrid_smoothSumSmall_eq
import Theorems.hex_a6.hex_e8.Thm_Young_Hybrid_sum_small_regroup
import Mathlib

/-!
# `S_{≤Y}` regrouped by `(q'*, r_k)` (blueprint, Prop. 5.3)

`sum_small_regroup`: in the expansion of `S_{≤Y}`, collect the moduli `q` with `r_k(q) = r` and
`q'* ∣ q'`. The `q`-dependence of each term is `w(q/Q) q'/φ(q') 1[(q', x₁x₂y₁y₂) = 1]`, so the
`q`-sum is `moduliSum`, which `sum_moduli_eq_shift` evaluates. What is left is
`r k · 1[orth mod rk] α_x χ*(x₁)\bar χ*(x₂) \bar{α_y χ*(y₁)\bar χ*(y₂)}`.
-/

open Finset
open scoped ComplexConjugate

namespace Young.Hybrid

























end Young.Hybrid



open Finset
open scoped ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **`S_{≤Y}` regrouped**, after the `t`-integral. -/
theorem solution (w : YWeight) {Q T N Y : ℝ} {k : ℕ} (hk : 1 ≤ k) (hT : 0 < T)
    (α : ℕ × ℕ → ℂ) :
    ((smoothSumP w (k := k) (fun _ ψ ↦ (charSize ψ : ℝ) ≤ Y) Q T N α : ℝ) : ℂ) =
      ∑ x ∈ allPrim ⌊2 * Q⌋₊, ∑ r ∈ moduliW Q, ∑ u ∈ pairs N, ∑ v ∈ pairs N,
        (if ((x.1 * r : ℕ) : ℝ) ≤ Y ∧ orthCond (r * k) u v then
          ((r * k : ℕ) : ℂ) * charPart α x u v * moduliSum w Q k r x.1 (u.1 * u.2 * v.1 * v.2)
        else 0) * wHat w T (logRatio u v) := by
  rw [smoothSumSmall_eq w hk hT α]
  exact sum_small_regroup w Q Y N α fun u v ↦ wHat w T (logRatio u v)
