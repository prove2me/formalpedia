-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ComponentsGenericCount_encard_biUnion_le_490c7e88cc06
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:04:07.269732+00:00
-- url     : https://prove2.me/submissions/50dbe83c-bb38-4187-afd8-94c3ca20cf54

import Mathlib.Data.Set.Card.Arithmetic
set_option autoImplicit false
open scoped BigOperators

theorem solution {ι α : Type*} (F : Finset ι) (S : ι → Set α) :
    (⋃ i ∈ F, S i).encard ≤ ∑ i ∈ F, (S i).encard := by
  exact Finset.set_encard_biUnion_le F S
