-- Prove2me | solution 1 for HolmesPeres2026.thm11
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:14:17.487449+00:00
-- url     : https://prove2.me/submissions/590f0da9-3684-4daf-835b-837b5e14ae65
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_79.hex_6c.Def_HolmesPeres2026_Defs
import Theorems.hex_d3.hex_7e.Thm_HolmesPeres2026_prop21
import Theorems.hex_9a.hex_fa.Thm_HolmesPeres2026_lemma31
import Theorems.hex_03.hex_37.Thm_HolmesPeres2026_coverTime_ge_one
import Theorems.hex_69.hex_a4.Thm_HolmesPeres2026_thm11_reduction
import Mathlib

open HolmesPeres2026

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (P : V → V → ℝ) (hP : IsStochastic P)
    (hirr : IsIrreducible P) (hV : 2 ≤ Fintype.card V)
    (L : V → ℕ) (hL : ∀ v, 1 ≤ L v) :
    (∀ x, StrictAntiOn (fun q => expCover (lazy P q) x L) (Set.Ioc 0 1)) ∧
      StrictAntiOn (fun q => ⨆ x, expCover (lazy P q) x L) (Set.Ioc 0 1) := by
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact thm11_reduction P L (fun x q hq => prop21 P hP hirr hV L hL x hq)
    (fun x k hk => lemma31 P hP hirr hV x k hk)
    (fun x => lt_of_lt_of_le one_pos (coverTime_ge_one P hP hirr hV x))
