-- Prove2me | solution 1 for Young.Hybrid.theorem11_of_prim
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:56:18.170337+00:00
-- url     : https://prove2.me/submissions/8a7fe79b-378f-4d1a-8f89-daa664fac0da

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_6c.hex_7a.Thm_Young_Hybrid_hBound_all_of_prim
import Theorems.hex_16.hex_da.Thm_Young_Hybrid_theorem11_of_theta
import Mathlib

/-!
# From primitive `θ` to all `θ`

Young's Section 5 proves Theorems 1.5 and 1.6 for the norm `Δ_prim` (his (5.7)), where `θ` runs
over the primitive characters mod `k` only. Every `θ` mod `k` is induced by a unique primitive
`θ*` mod some `j ∣ k`, and `λ_{χθ,t}(a, b) = λ_{χθ*,t}(a, b)` when `(ab, k) = 1` and `0` otherwise.
Hence (`youngBound_all_of_prim`)

`Δ(Q, k, T, N) ≤ ∑_{j ∣ k} Δ_prim(Q, j, T, N)`,

and with the divisor bound every bound `H1(e)`, `H2(e)` for `Δ_prim` transfers to `Δ`
(`h1_all_of_prim`, `h2_all_of_prim`). So Theorems 1.5 and 1.6 for `Δ_prim` give Theorem 1.1
(`theorem11_of_prim`).
-/

open Finset MeasureTheory Real

namespace Young.Hybrid



















/-! ### Transferring `H1` and `H2` -/



theorem h1_all_of_prim {e : ℝ} (he : 1 ≤ e) (h : H1 primΘ e) : H1 allΘ e := by
  refine hBound_all_of_prim (F := fun Q k T N ↦ Q ^ 2 * k * T + N ^ e) ?_ ?_ h
  · intro Q k T N hQ hk hT hN
    have : 0 ≤ N ^ e := rpow_nonneg (by linarith) e
    positivity
  · intro Q j k T N hQ hj hjk hT hN
    have : (j : ℝ) ≤ k := by exact_mod_cast hjk
    have : 0 ≤ Q ^ 2 := sq_nonneg Q
    gcongr

theorem h2_all_of_prim {e : ℝ} (he : 1 ≤ e) (h : H2 primΘ e) : H2 allΘ e := by
  refine hBound_all_of_prim (F := fun Q k T N ↦ (Q ^ 2 * k * T) ^ e + N) ?_ ?_ h
  · intro Q k T N hQ hk hT hN
    have : 0 ≤ (Q ^ 2 * k * T) ^ e := rpow_nonneg (by positivity) e
    positivity
  · intro Q j k T N hQ hj hjk hT hN
    have : (j : ℝ) ≤ k := by exact_mod_cast hjk
    gcongr



end Young.Hybrid



open Finset MeasureTheory Real
open Young
open Young.Hybrid

/-- **Theorem 1.1 from Theorems 1.5 and 1.6 for primitive `θ`**, the form Young's Section 5
proves (his (5.7)). -/
theorem solution (T15 : Theorem15' primΘ) (T16 : Theorem16' primΘ) : Theorem11 :=
  theorem11_of_theta T15 T16 (fun _ he1 _ h ↦ h1_all_of_prim he1 h)
    (fun _ he1 _ h ↦ h2_all_of_prim he1 h)
