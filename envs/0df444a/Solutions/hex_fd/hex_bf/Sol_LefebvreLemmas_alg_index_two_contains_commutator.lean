-- Prove2me | solution 1 for LefebvreLemmas.alg_index_two_contains_commutator
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:41:34.946539+00:00
-- url     : https://prove2.me/submissions/22deaae8-f037-42a8-9c8d-941b2aee7031

import Mathlib

set_option autoImplicit false

theorem solution {G : Type*} [Group G] (H : Subgroup G) (hH : H.index = 2) : commutator G ≤ H := by
  rw [commutator_def, Subgroup.commutator_le]
  intro a _ b _
  simp only [commutatorElement_def, Subgroup.mul_mem_iff_of_index_two hH, inv_mem_iff]
  tauto
