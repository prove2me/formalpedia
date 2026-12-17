-- Prove2me | solution 1 for Sublemma.MO.mo_510456
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:07:16.909537+00:00
-- url     : https://prove2.me/submissions/4e853a60-5e05-4359-92e9-fc9f2a8f425c

import Mathlib
import Definitions.hex_1d.hex_44.Def_Sublemma_Rem_mo_510456

set_option autoImplicit false

open Problem

theorem solution :
    FirstAt 10 2 0 5 ∧ FirstAt 10 2 3 15 ∧ FirstAt 10 2 4 2 ∧ FirstAt 10 2 5 25 ∧
    FirstAt 10 2 6 3 ∧ FirstAt 10 2 7 35 ∧ FirstAt 10 2 8 4 ∧ FirstAt 10 2 9 45 ∧
    (∀ d ∈ Finset.range 10, ∃ k ∈ Finset.Icc 1 45, FirstAt 10 2 d k) := by
  decide +kernel
