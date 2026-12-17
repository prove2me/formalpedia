-- Prove2me | solution 1 for Young.Hybrid.gcd_conductor_prodChar
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:42:04.421402+00:00
-- url     : https://prove2.me/submissions/0e5b4a17-5be4-4511-8276-08e51d6a30fd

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
import Theorems.hex_f5.hex_cb.Thm_Young_Hybrid_conductor_prodChar_dvd
import Theorems.hex_02.hex_cd.Thm_Young_Hybrid_prodChar_comm_apply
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

theorem conductor_prodChar_comm {q p : ℕ} [NeZero q] [NeZero p] (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ p) : (prodChar ψ χ).conductor = (prodChar χ ψ).conductor := by
  have : NeZero (p * q) := ⟨mul_ne_zero (NeZero.ne p) (NeZero.ne q)⟩
  have e : prodChar ψ χ = DirichletCharacter.changeLevel (dvd_of_eq (mul_comm q p))
      (prodChar χ ψ) := by
    ext u
    have hu : Nat.Coprime (u : ZMod (p * q)).val (p * q) :=
      (ZMod.isUnit_iff_coprime _ _).1 (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
    have key : ∀ (Φ : DirichletCharacter ℂ (p * q)), Φ u = Φ ((u : ZMod (p * q)).val) := by
      intro Φ; rw [ZMod.natCast_zmod_val]
    rw [key, key, prodChar_comm_apply]
    have hc' : IsCoprime ((u : ZMod (p * q)).val : ℤ) ((p * q : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.2 hu
    have := DirichletCharacter.changeLevel_eq_cast_of_dvd' (prodChar χ ψ)
      (dvd_of_eq (mul_comm q p)) hc'
    simp only [Int.cast_natCast] at this
    rw [this]
  rw [e, DirichletCharacter.conductor_changeLevel]

theorem conductor_prodChar_dvd_mul {q p : ℕ} [NeZero q] [NeZero p] (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ p) :
    (prodChar χ ψ).conductor ∣ χ.conductor * ψ.conductor := by
  have : NeZero (q * p) := ⟨mul_ne_zero (NeZero.ne q) (NeZero.ne p)⟩
  have h := DirichletCharacter.conductor_mul_dvd_lcm_conductor
    (DirichletCharacter.changeLevel (dvd_mul_right q p) χ)
    (DirichletCharacter.changeLevel (dvd_mul_left p q) ψ)
  rw [DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_changeLevel] at h
  exact h.trans (Nat.lcm_dvd_mul _ _)

























end Young.Hybrid



open Finset
open scoped ComplexConjugate
open Young
open Young.Hybrid

/-- **`(cond(θχ), q') = cond χ`** for `θ mod A`, `χ mod q'` with `(A, q') = 1`. -/
theorem solution {A B : ℕ} [NeZero A] [NeZero B] (hAB : Nat.Coprime A B)
    (θ : DirichletCharacter ℂ A) (χ : DirichletCharacter ℂ B) :
    Nat.gcd (prodChar θ χ).conductor B = χ.conductor := by
  have hθ : θ.conductor ∣ A := θ.conductor_dvd_level
  have hχ : χ.conductor ∣ B := χ.conductor_dvd_level
  have hcop : Nat.Coprime χ.conductor θ.conductor :=
    (hAB.coprime_dvd_left hθ).coprime_dvd_right hχ |>.symm
  apply Nat.dvd_antisymm
  · have h1 := conductor_prodChar_dvd_mul θ χ
    have h2 : Nat.gcd (prodChar θ χ).conductor B ∣ Nat.gcd (θ.conductor * χ.conductor) B :=
      Nat.gcd_dvd_gcd_of_dvd_left _ h1
    rw [Nat.Coprime.gcd_mul_left_cancel _ (hAB.coprime_dvd_left hθ),
      Nat.gcd_eq_left hχ] at h2
    exact h2
  · refine Nat.dvd_gcd ?_ hχ
    have h := conductor_prodChar_dvd χ θ
    rw [conductor_prodChar_comm] at h
    exact hcop.dvd_of_dvd_mul_right (h.trans (Nat.lcm_dvd_mul _ _))
