-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_7_involution_centralizers
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:50:47.635131+00:00
-- url     : https://prove2.me/submissions/44698155-51c0-4315-b4c3-48401569877a

import Mathlib

set_option autoImplicit false

open Equiv

theorem solution :
    (∀ g : Perm (Fin 4), Perm.sign g = 1 → g * g = 1 → g ≠ 1 →
      ((Finset.univ.filter fun h : Perm (Fin 4) =>
          Perm.sign h = 1 ∧ h * g = g * h) =
        Finset.univ.filter fun h : Perm (Fin 4) => Perm.sign h = 1 ∧ h * h = 1) ∧
      (Finset.univ.filter fun h : Perm (Fin 4) =>
          Perm.sign h = 1 ∧ h * g = g * h).card = 4) ∧
    (∀ g : Perm (Fin 5), Perm.sign g = 1 → g * g = 1 → g ≠ 1 →
      (Finset.univ.filter fun h : Perm (Fin 5) =>
          Perm.sign h = 1 ∧ h * g = g * h).card = 4 ∧
      ∀ h : Perm (Fin 5), Perm.sign h = 1 → h * g = g * h → h * h = 1) := by
  constructor
  · decide +kernel
  · decide +kernel
