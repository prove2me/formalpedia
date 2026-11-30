-- Prove2me | solution 1 for GlobalTheory.exists_pow_eq_span_singleton_of_intCast_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:33:06.62468+00:00
-- url     : https://prove2.me/submissions/2f6b7380-3bcd-446d-b809-7e755bc8a89b

import Mathlib
import Definitions.hex_19.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassGroupTorsionPrincipalPower
import Theorems.hex_ab.hex_cf.Thm_GlobalTheory_finite_setOf_le_one_intCast_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Submodule
namespace GlobalTheory
theorem _root_.solution : ∀ (A K : Type) [CommRing A] [IsDomain A] [Module.Finite ℤ A]
    [Field K] [Algebra A K] [IsFractionRing A K] (M : ℤ), M ≠ 0 →
    (∀ I J : Submodule A K, I * J = 1 →
      ∃ x : K, x ≠ 0 ∧ Submodule.span A {x} * I ≤ 1 ∧ (M : K) ∈ Submodule.span A {x} * I) →
    ∀ I J : Submodule A K, I * J = 1 → ∃ e : ℕ, 0 < e ∧ ∃ x : K, I ^ e = Submodule.span A {x} := by
  intro A K _ _ _ _ _ _ M hM H I J hIJ
  have hpow : ∀ n : ℕ, I ^ n * J ^ n = 1 := fun n => by rw [← mul_pow, hIJ, one_pow]
  choose x hx0 hxle hxM using fun n : ℕ => H (I ^ n) (J ^ n) (hpow n)
  have step : ∀ a c : ℕ, 0 < c → span A {x a} * I ^ a = span A {x (a + c)} * I ^ (a + c) →
      ∃ e : ℕ, 0 < e ∧ ∃ y : K, I ^ e = span A {y} := by
    intro a c hc h
    have h1 : span A {x a} = span A {x (a + c)} * I ^ c :=
      calc span A {x a} = span A {x a} * I ^ a * J ^ a := by rw [mul_assoc, hpow, mul_one]
        _ = span A {x (a + c)} * I ^ (a + c) * J ^ a := by rw [h]
        _ = span A {x (a + c)} * I ^ c * (I ^ a * J ^ a) := by rw [pow_add]; ring
        _ = _ := by rw [hpow, mul_one]
    refine ⟨c, hc, (x (a + c))⁻¹ * x a, ?_⟩
    calc I ^ c = span A {(x (a + c))⁻¹} * span A {x (a + c)} * I ^ c := by
          rw [span_mul_span, Set.singleton_mul_singleton, inv_mul_cancel₀ (hx0 _), ← one_eq_span, one_mul]
      _ = span A {(x (a + c))⁻¹} * span A {x a} := by rw [mul_assoc, h1]
      _ = _ := by rw [span_mul_span, Set.singleton_mul_singleton]
  haveI : Finite {N : Submodule A K | N ≤ 1 ∧ (M : K) ∈ N} :=
    (finite_setOf_le_one_intCast_mem A K M hM).to_subtype
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (⟨span A {x n} * I ^ n, hxle n, hxM n⟩ : {N : Submodule A K | N ≤ 1 ∧ (M : K) ∈ N}))
  have he' := congrArg Subtype.val he
  simp only at he'
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    exact step a (c + 1) (Nat.succ_pos c) (by rw [← add_assoc]; exact he')
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    exact step b (c + 1) (Nat.succ_pos c) (by rw [← add_assoc]; exact he'.symm)
end GlobalTheory
