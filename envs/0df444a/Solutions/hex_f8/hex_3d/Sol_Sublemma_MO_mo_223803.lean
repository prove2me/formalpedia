-- Prove2me | solution 1 for Sublemma.MO.mo_223803
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:41:32.928982+00:00
-- url     : https://prove2.me/submissions/0cf9cc7b-e97c-43ee-bdc9-000fff34a3ea

import Mathlib
import Definitions.hex_fb.hex_a1.Def_Sublemma_Rem_mo_223803

set_option autoImplicit false

open Problem
open Polynomial

open Problem Polynomial

theorem solution : ∀ p ∈ ({5, 7, 11, 13} : Finset ℕ), MirRel p := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
  · simp [MirRel, mir, Finset.sum_Icc_succ_top]
    ring_nf
    reduce_mod_char
    ring_nf
    reduce_mod_char
