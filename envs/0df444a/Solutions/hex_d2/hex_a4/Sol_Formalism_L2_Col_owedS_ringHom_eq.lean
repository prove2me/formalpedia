-- Prove2me | solution 1 for Formalism.L2.Col.owedS_ringHom_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:27:16.077918+00:00
-- url     : https://prove2.me/submissions/c0aade63-1fbe-4bfa-9284-91b88a84e198

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
namespace Formalism.L2.Col
theorem _root_.solution {A B : Type} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDomain B] [IsNoetherianRing B]
    (φ φ' : A →+* B) (w : Ideal B) (hw : w ≠ ⊤) (P : Ideal A) [hPp : P.IsPrime] (hP0 : P ≠ ⊥)
    (hφ : ∀ x ∈ P, φ x ∈ w) (hφ' : ∀ x ∈ P, φ' x ∈ w) (p : ℕ) (hp : (p : A) ∈ P) (hp2 : (p : A) ∉ P ^ 2)
    (hZ : ∀ x : A, ∃ a : ℤ, x - (a : A) ∈ P) : φ = φ' := by
  have hsup : Ideal.span {(p : A)} ⊔ P ^ 2 = P := by
    have h1 : P ^ (1 + 1) < Ideal.span {(p : A)} ⊔ P ^ 2 := by
      refine lt_of_le_of_ne le_sup_right ?_
      intro h
      apply hp2
      have : (p : A) ∈ Ideal.span {(p : A)} ⊔ P ^ 2 := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
      rw [← h] at this
      exact this
    have h2 : Ideal.span {(p : A)} ⊔ P ^ 2 ≤ P ^ 1 := by
      rw [pow_one]
      exact sup_le ((Ideal.span_singleton_le_iff_mem _).2 hp) (Ideal.pow_le_self (by norm_num))
    have := Ideal.eq_prime_pow_of_succ_lt_of_le hP0 h1 h2
    rwa [pow_one] at this
  have key : ∀ (n : ℕ) (x : A), φ x - φ' x ∈ w ^ n := by
    intro n
    induction n with
    | zero =>
      intro x
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ n ih =>
      have hprod : ∀ r ∈ P, ∀ s ∈ P, φ (r * s) - φ' (r * s) ∈ w ^ (n + 1) := by
        intro r hr s hs
        have e : φ (r * s) - φ' (r * s) = (φ s - φ' s) * φ r + (φ r - φ' r) * φ' s := by
          rw [map_mul, map_mul]; ring
        rw [e, pow_succ]
        exact Ideal.add_mem _ (Ideal.mul_mem_mul (ih s) (hφ r hr)) (Ideal.mul_mem_mul (ih r) (hφ' s hs))
      have hsq : ∀ z ∈ P ^ 2, φ z - φ' z ∈ w ^ (n + 1) := by
        intro z hz
        rw [sq] at hz
        refine Submodule.mul_induction_on hz (fun r hr s hs => hprod r hr s hs) (fun a b ha hb => ?_)
        have e : φ (a + b) - φ' (a + b) = (φ a - φ' a) + (φ b - φ' b) := by
          rw [map_add, map_add]; ring
        rw [e]
        exact Ideal.add_mem _ ha hb
      have hP : ∀ y ∈ P, φ y - φ' y ∈ w ^ (n + 1) := by
        intro y hy
        rw [← hsup] at hy
        obtain ⟨y1, hy1, z, hz, rfl⟩ := Submodule.mem_sup.1 hy
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hy1
        have e : φ (c * (p : A) + z) - φ' (c * (p : A) + z) = (φ c - φ' c) * φ (p : A) + (φ z - φ' z) := by
          rw [map_add, map_add, map_mul, map_mul, map_natCast, map_natCast]; ring
        rw [e]
        refine Ideal.add_mem _ ?_ (hsq z hz)
        rw [pow_succ]
        exact Ideal.mul_mem_mul (ih c) (hφ _ hp)
      intro x
      obtain ⟨a, ha⟩ := hZ x
      have e : φ x - φ' x = φ (x - (a : A)) - φ' (x - (a : A)) := by
        rw [map_sub, map_sub, map_intCast, map_intCast]; ring
      rw [e]
      exact hP _ ha
  ext x
  have h0 : φ x - φ' x ∈ (⨅ i, w ^ i : Ideal B) := by
    rw [Ideal.mem_iInf]
    exact fun n => key n x
  rw [Ideal.iInf_pow_eq_bot_of_isDomain w hw, Ideal.mem_bot] at h0
  exact sub_eq_zero.1 h0
end Formalism.L2.Col
