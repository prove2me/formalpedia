-- Prove2me | solution 1 for WeilConjectures.ArtinApprox.Sep.linearIndependent_pow_residueField_of_ker
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:15:34.917944+00:00
-- url     : https://prove2.me/submissions/b9e22751-9739-49aa-b98e-81b732bceb9d

import Mathlib
import Definitions.hex_8a.hex_a1.Def_WeilConjectures_ArtinApprox_SepSmooth

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.ArtinApprox.Sep.linearIndependent_pow_residueField_of_ker`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.ArtinApprox.Sep

open IsLocalRing MvPolynomial

universe u v

section Residue

variable {K : Type*} [Field K] {P : Type*} [CommRing P] [Algebra K P]
  {D : Type*} [CommRing D] [IsDomain D] [Algebra K D] (ψ : P →ₐ[K] D)

attribute [local instance] isPrime_ker_algHom

/-- $p$-th powers preserve linear independence in a residue field -/
theorem _root_.solution (p : ℕ)
    (hD : ∀ (n : ℕ) (a : Fin n → D), LinearIndependent K a → LinearIndependent K fun i ↦ a i ^ p)
    {n : ℕ} (z : Fin n → ResidueField (Localization.AtPrime (RingHom.ker ψ)))
    (hz : LinearIndependent K z) : LinearIndependent K fun i ↦ z i ^ p := by
  classical
  set I := RingHom.ker ψ
  set A := Localization.AtPrime I
  choose α hα using fun j ↦ residue_surjective (z j)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite I.primeCompl α
  choose a' ha' using hb
  set β := resAlgHom ψ (b : P) with hβ
  have hβ0 : β ≠ 0 := by
    rw [hβ, Ne, resAlgHom_eq_zero_iff]
    exact b.2
  have hres : ∀ j, resAlgHom ψ (a' j) = β * z j := by
    intro j
    change residue A (algebraMap P A (a' j)) = residue A (algebraMap P A b) * z j
    rw [ha' j, Algebra.smul_def, map_mul, hα]

  have hu : LinearIndependent K fun j ↦ ψ (a' j) := by
    rw [Fintype.linearIndependent_iff] at hz ⊢
    intro c hc i
    have h1 : ψ (∑ j, c j • a' j) = 0 := by simpa [map_sum] using hc
    rw [← resAlgHom_eq_zero_iff, map_sum] at h1
    simp only [map_smul, hres] at h1
    have h2 : β * ∑ j, c j • z j = 0 := by
      rw [Finset.mul_sum]
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_smul_comm]
    exact hz c ((mul_eq_zero.mp h2).resolve_left hβ0) i
  have hup := hD n _ hu
  rw [Fintype.linearIndependent_iff] at hup ⊢
  intro c hc i
  have h1 : resAlgHom ψ (∑ j, c j • a' j ^ p) = 0 := by
    rw [map_sum]
    simp only [map_smul, map_pow, hres, mul_pow]
    have : ∑ j, c j • (β ^ p * z j ^ p) = β ^ p * ∑ j, c j • z j ^ p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_smul_comm]
    rw [this, hc, mul_zero]
  rw [resAlgHom_eq_zero_iff, map_sum] at h1
  simp only [map_smul, map_pow] at h1
  exact hup c h1 i

end Residue

end WeilConjectures.ArtinApprox.Sep
end

end
