-- Prove2me | solution 1 for NUS.m_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:16:10.388709+00:00
-- url     : https://prove2.me/submissions/fa8e049c-fdbe-44f8-b01d-829d01de1642

import Mathlib
import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Theorems.hex_9e.hex_86.Thm_NUS_hasNoUniqueSum_univ

set_option autoImplicit false
open NUS
open Finset
variable {G : Type*} [AddCommGroup G]
namespace NUS
theorem _root_.solution (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ A : Finset (ZMod p), A.card = m p ∧ 2 ≤ m p ∧ HasNoUniqueSum A := by
  have hmem : m p ∈ {k | ∃ A : Finset (ZMod p), A.card = k ∧ 2 ≤ k ∧ HasNoUniqueSum A} := by
    apply Nat.sInf_mem
    refine ⟨p, univ, ?_, hp.out.two_le, hasNoUniqueSum_univ p hp2⟩
    haveI : NeZero p := ⟨hp.out.pos.ne'⟩
    rw [card_univ, ZMod.card]
  obtain ⟨A, hA, h2, hnus⟩ := hmem
  exact ⟨A, hA, h2, hnus⟩
end NUS
