-- Prove2me | solution 1 for NUS.exists_minimal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:55:59.123779+00:00
-- url     : https://prove2.me/submissions/9f640270-5366-4ef2-a51f-b4e54b07e396

import Mathlib
import Definitions.hex_f7.hex_92.Def_NUSLean_Defs

set_option autoImplicit false
open NUS
open Finset
variable {G : Type*} [AddCommGroup G]
namespace NUS
theorem _root_.solution (A : Finset G) :
    2 ≤ A.card → HasNoUniqueSum A →
      ∃ B, B ⊆ A ∧ 2 ≤ B.card ∧ HasNoUniqueSum B ∧
        ∀ C, C ⊂ B → 2 ≤ C.card → ¬HasNoUniqueSum C := by
  induction A using Finset.strongInduction with
  | _ A ih =>
    intro h2 h
    by_cases hmin : ∀ C, C ⊂ A → 2 ≤ C.card → ¬HasNoUniqueSum C
    · exact ⟨A, Finset.Subset.refl A, h2, h, hmin⟩
    · push Not at hmin
      obtain ⟨C, hCA, hC2, hCnus⟩ := hmin
      obtain ⟨B, hBC, hB2, hBnus, hBmin⟩ := ih C hCA hC2 hCnus
      exact ⟨B, hBC.trans hCA.subset, hB2, hBnus, hBmin⟩
end NUS
