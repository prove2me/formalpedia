-- Prove2me | solution 2 for EigenvalueLocalizationRootGeometry.prod1_eq_except_lt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:09:11.774224+00:00
-- url     : https://prove2.me/submissions/c26ead73-1abd-432a-b640-c8a65bb6c0f3

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry

theorem solution (x : Nat → Int) (idx : Nat) :
    ∀ m : Nat, m < idx → prod1 x m = prodExcept x idx m
  | 0, _ => rfl
  | m + 1, hm => by
    rw [prod1, prodExcept]
    have hne : m + 1 ≠ idx := by omega
    simp only [hne, ↓reduceIte]
    rw [solution x idx m (by omega)]
