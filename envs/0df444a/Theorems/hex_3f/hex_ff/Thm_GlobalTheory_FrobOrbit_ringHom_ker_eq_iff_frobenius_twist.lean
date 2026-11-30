-- Prove2me | Theorems.hex_3f.hex_ff.Thm_GlobalTheory_FrobOrbit_ringHom_ker_eq_iff_frobenius_twist
-- name    : GlobalTheory.FrobOrbit.ringHom_ker_eq_iff_frobenius_twist
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:49:32.097801+00:00
-- url     : https://prove2.me/theorems/3fff627f-f27d-53a7-b689-73f82d3a635b
-- title:
--   Frob Orbit: ring Hom ker eq iff frobenius twist
-- statement:
--   The Frob Orbit construction uses the ring Hom ker eq iff frobenius twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingHomKerEqIffFrobeniusTwist.lean#L96-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingHomKerEqIffFrobeniusTwist.lean#L96-L150

import Mathlib
import Definitions.hex_1c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueEqZeroIffV
import Definitions.hex_7a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomKerEqIffFrobeniusTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.FrobOrbit

theorem GlobalTheory.FrobOrbit.ringHom_ker_eq_iff_frobenius_twist :
    ∀ (R k : Type) [CommRing R] [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (f : R →+* k) (h : ℕ),
      0 < h → Nat.card (R ⧸ RingHom.ker f) = p ^ h →
      (∀ x : k, x ^ p ^ h = x → ∃ a, f a = x) ∧
      ∃ F : ZMod h → (R →+* k), (∀ s a, F s a = f a ^ p ^ s.val) ∧
        (∀ s a, F (s + 1) a = F s a ^ p) ∧ Function.Injective F ∧
        ∀ g : R →+* k, RingHom.ker g = RingHom.ker f ↔ ∃ s, F s = g := by sorry
