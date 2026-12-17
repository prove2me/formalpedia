-- Prove2me | solution 1 for Young.Hybrid.coprime_kPart_mul_kCompl
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:43:03.64661+00:00
-- url     : https://prove2.me/submissions/bead5d3f-dea5-42c4-a04f-332564f6d979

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
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_cc.hex_ab.Thm_Young_Hybrid_kCompl_coprime
import Theorems.hex_24.hex_82.Thm_Young_Hybrid_kPart_coprime_kCompl
import Mathlib

/-!
# The characters of `S_{≤Y}` (blueprint, Prop. 5.3, first step)

Write `q = r_k q'` with `r_k = kPart q k` and `q' = kCompl q k`. By CRT each `ψ mod qk` is `θχ`
with `θ mod r_k k` and `χ mod q'`, and `χ` is the lift of a unique primitive `χ*` mod a divisor
`q'* ∣ q'`. The size of `ψ` is `charSize ψ = q'* r_k`.

* `gcd_conductor_prodChar`: `(cond(θχ), q') = cond χ` when the levels are coprime.
* `charSize_eq`: `charSize (θχ) = cond χ · r_k`.
* `sum_small_eq`: `∑_{ψ mod qk, size ≤ Y} F(ψ) = ∑_θ ∑_{q'* ∣ q'} ∑*_{χ* mod q'*} 1[q'* r_k ≤ Y] F(θ χ*)`.
-/

open Finset
open scoped ComplexConjugate

namespace Young.Hybrid





























end Young.Hybrid



open Finset
open scoped ComplexConjugate
open Young
open Young.Hybrid

theorem solution (q k : ℕ) : Nat.Coprime (kPart q k * k) (kCompl q k) :=
  Nat.Coprime.mul_left (kPart_coprime_kCompl q k) (kCompl_coprime q k).symm
