-- Prove2me | solution 1 for Young.Hybrid.kCompl_coprime
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:22:52.446959+00:00
-- url     : https://prove2.me/submissions/ee512120-edbe-4df3-967a-c2d0614bed38

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# The conductor split `S ≤ S_∞ − S_{≤Y}` (Young's Section 5.2)

Write `q = r_k q'` with `r_k ∣ k^∞` the `k`-smooth part of `q` and `(q', k) = 1`
(`kPart`, `kCompl`). For `ψ mod qk` Young measures the size `cond_{q'}(ψ) · r_k`, where
`cond_{q'}(ψ) = (cond ψ, q')` is the conductor of the `q'`-component of `ψ` (`charSize`).
For primitive `ψ` this is `q`. Since `w(q/Q) = 0` unless `q > Q/4`, for `Y ≤ Q/4` the
primitive characters all have size `> Y`, so

`S ≤ S_{>Y} = S_∞ − S_{≤Y}` (`smoothSum_le_sub`),

where `S_∞` sums over all `ψ mod qk` and `S_{≤Y}` over those of size `≤ Y`.
-/

open Finset MeasureTheory

namespace Young.Hybrid

































end Young.Hybrid



open Finset MeasureTheory
open Young
open Young.Hybrid

theorem solution (q k : ℕ) : Nat.Coprime (kCompl q k) k := by
  unfold kCompl
  refine Nat.Coprime.prod_left fun p hp ↦ ?_
  rw [mem_filter] at hp
  exact Nat.Coprime.pow_left _
    ((Nat.Prime.coprime_iff_not_dvd (Nat.prime_of_mem_primeFactors hp.1)).2 hp.2)
