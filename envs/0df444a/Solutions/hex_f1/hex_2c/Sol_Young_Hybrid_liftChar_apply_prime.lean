-- Prove2me | solution 1 for Young.Hybrid.liftChar_apply_prime
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:57:43.22541+00:00
-- url     : https://prove2.me/submissions/b2d4fe9b-a211-49bb-b417-c3b3768d56ce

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
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_6a.hex_4a.Thm_Young_Hybrid_liftChar_apply
import Theorems.hex_46.hex_95.Thm_Young_Hybrid_mem_primSigma
import Mathlib

/-!
# `S_{≤Y}` expanded (blueprint, Prop. 5.3)

`smoothGP_small_eq`: the integrand of `S_{≤Y}` as a sum over moduli `q`, primitive `χ*` mod
`q'* ∣ q'` with `q'* r_k ≤ Y`, and pairs `x, y`:
`Σ_q Σ_{χ*} Σ_{x,y} w(q/Q) (qk/φ(q')) 1[orth mod r_k k] α_x χ(x₁)\bar χ(x₂) \bar{α_y χ(y₁) \bar χ(y₂)} · w(|t|/T) e^{it log(x₁y₂/(y₁x₂))}`,
where `χ` is `χ*` lifted to level `q'`. The weight `qk/φ(qk)` and the `θ`-orthogonality factor
`φ(r_k k)` combine to `qk/φ(q')`.
-/

open Finset
open scoped ComplexConjugate

namespace Young.Hybrid













end Young.Hybrid



open Finset
open scoped ComplexConjugate
open Young
open Young.Hybrid

/-- **The lifted character**: `χ(n) = χ*(n) 1[(n, q') = 1]`. -/
theorem solution {q' : ℕ} {x : Σ j : ℕ, DirichletCharacter ℂ j} (hx : x ∈ primSigma q')
    (n : ℕ) : liftChar q' x n = x.2 n * (if Nat.Coprime n q' then 1 else 0) := by
  rw [liftChar_apply (mem_primSigma.1 hx).1.1]
  split_ifs <;> simp
