-- Prove2me | solution 1 for GlobalTheory.TeichGalois.exists_coprime_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:17:10.469873+00:00
-- url     : https://prove2.me/submissions/263582fa-318c-473a-96e3-2ae5f32d9acd

import Mathlib
import Definitions.hex_51.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingMemCoefficientField
import Definitions.hex_38.hex_be.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsRingEquivOfIsTranscendenceBasis
import Definitions.hex_32.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FbarExistsComplexAutCompEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory GlobalTheory.TeichGalois
variable {g : ℕ} [Fact g.Prime]
theorem solution {x : Formalism.CyclotomicNorms.Fbar g} (hx : x ≠ 0) :
    ∃ m : ℕ, g.Coprime m ∧ x ^ m = 1 := by
  let K := IntermediateField.adjoin (ZMod g) ({x} : Set (Formalism.CyclotomicNorms.Fbar g))
  haveI : FiniteDimensional (ZMod g) K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  haveI : Finite K := Module.finite_of_finite (ZMod g)
  have hxK : (⟨x, IntermediateField.mem_adjoin_simple_self _ x⟩ : K) ≠ 0 := by
    intro h; apply hx; simpa using congrArg Subtype.val h
  let u := Units.mk0 _ hxK
  have hn : x ^ orderOf u = 1 := by
    have h3 : (u : K) ^ orderOf u = 1 := by
      rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
    have h4 : ((u : K) : Formalism.CyclotomicNorms.Fbar g) ^ orderOf u = 1 := by
      rw [← IntermediateField.coe_pow, h3, IntermediateField.coe_one]
    exact h4
  have hpos : 0 < orderOf u := orderOf_pos u
  obtain ⟨a, m, hm, heq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hpos.ne' g (Fact.out : g.Prime).ne_one
  refine ⟨m, (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hm, ?_⟩
  have h2 : (x ^ m - 1) ^ (g ^ a) = 0 := by
    rw [sub_pow_char_pow, one_pow, ← pow_mul, mul_comm, ← heq, hn, sub_self]
  exact sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero _ (Fact.out : g.Prime).ne_zero) |>.1 h2)
