-- Prove2me | solution 1 for Young.Hybrid.sum_char_eq_sum_primitive
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:22:45.850679+00:00
-- url     : https://prove2.me/submissions/2306fdb3-c1c3-46b5-9e15-9b01433ea40f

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
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_d8.hex_d8.Thm_Young_Hybrid_conductor_liftChar
import Theorems.hex_46.hex_95.Thm_Young_Hybrid_mem_primSigma
import Mathlib

/-!
# Character detection and primitive reduction (blueprint, Prop. 5.5, Step 6)

After the divisor switch the modulus is `r = r₀ r₁` with `r₀ ∣ (k g)^∞` and `(r₁, k g) = 1`, and the
condition `r₁ ∣ m₁ − m₂` is detected by characters mod `r₁`. Each such character is induced by a
unique primitive character `χ*` mod a divisor `q' ∣ r₁`. This file proves the exact identities.

* `sum_char_eq_sum_primitive`: `∑_{θ mod k} G(θ) = ∑_{j ∣ k} ∑*_{ψ mod j} G(ψ lifted to k)`. The lift
  is a bijection from primitive characters at divisors of `k` onto all characters mod `k`.
* `sum_primitive_mul_conj`: character detection through primitive characters,
  `∑_{j ∣ r} ∑*_{ψ mod j} 1[(m₁m₂, r) = 1] ψ(m₁) \bar ψ(m₂) = φ(r) 1[(m₂, r) = 1, m₁ ≡ m₂ (r)]`.
* `kPart_mul_kCompl'` and friends: `r = r_k · r'` with `r_k ∣ k^∞` and `(r', k) = 1`, here used
  with `k g` in place of `k`, and with `q'` for the split `r₁ = q' s₁ s₂`.
* `liftChar_apply_eq`: `χ(m) = χ*(m) 1[(m, s₂) = 1]`, where `s₂` is the part of `r₁/q'` coprime
  to `q'`.
* `totient_split`: `φ(q' s₁ s₂) = φ(q') s₁ φ(s₂)`.
-/

open Finset
open scoped ComplexConjugate

namespace Young.Hybrid

/-! ### Primitive characters at divisors parametrize all characters -/







theorem liftChar_injOn {k : ℕ} [NeZero k] : Set.InjOn (liftChar k) (primSigma k) := by
  rintro ⟨j₁, ψ₁⟩ h₁ ⟨j₂, ψ₂⟩ h₂ h
  rw [mem_coe, mem_primSigma] at h₁ h₂
  have hj : j₁ = j₂ := by
    have hc := congrArg DirichletCharacter.conductor h
    rwa [conductor_liftChar h₁.1.1 h₁.2, conductor_liftChar h₂.1.1 h₂.2] at hc
  subst hj
  simp only [liftChar, dif_pos h₁.1.1] at h
  rw [DirichletCharacter.changeLevel_injective h₁.1.1 h]







/-! ### Smooth and coprime parts -/















end Young.Hybrid



open Finset
open scoped ComplexConjugate
open Young
open Young.Hybrid

/-- **Every character mod `k` is the lift of exactly one primitive character at a divisor of `k`.** -/
theorem solution {k : ℕ} [NeZero k] {β : Type*} [AddCommMonoid β]
    (G : DirichletCharacter ℂ k → β) :
    ∑ θ, G θ = ∑ x ∈ primSigma k, G (liftChar k x) := by
  refine (sum_nbij (liftChar k) (fun _ _ ↦ mem_univ _) liftChar_injOn ?_ fun _ _ ↦ rfl).symm
  intro θ _
  refine ⟨⟨θ.conductor, θ.primitiveCharacter⟩, ?_, ?_⟩
  · rw [mem_coe, mem_primSigma]
    exact ⟨⟨θ.conductor_dvd_level, NeZero.ne k⟩, θ.primitiveCharacter_isPrimitive⟩
  · simp only [liftChar, dif_pos θ.conductor_dvd_level]
    exact θ.changeLevel_primitiveCharacter
