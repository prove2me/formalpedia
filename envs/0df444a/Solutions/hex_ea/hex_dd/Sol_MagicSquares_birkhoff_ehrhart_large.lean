-- Prove2me | solution 1 for MagicSquares.birkhoff_ehrhart_large
-- status  : ACCEPTED   (prove)
-- author  : @Yuxuan Xu
-- created : 2026-12-13T12:30:28.658228+00:00
-- url     : https://prove2.me/submissions/b8466386-8233-4cbc-94b0-ae8508c90b4e

import Theorems.hex_98.hex_5f.Thm_MagicSquares_ehrhart_macdonald_birkhoff_pos

open MagicSquares

theorem solution (n : Nat) (hn : 1 <= n) (p : Polynomial Rat)
    (hp : forall t : Nat, p.eval (t : Rat) = (semiMagicCount n t : Rat)) :
    forall t : Nat, n <= t -> p.eval (-(t : Rat)) =
      (-1 : Rat) ^ ((n - 1) ^ 2) *
        ((Set.ncard {M : Matrix (Fin n) (Fin n) Rat |
          (exists D, D ∈ doublyStochastic Rat (Fin n) ∧ M = (t : Rat) • D) ∧
          forall i j, 0 < M i j ∧ exists k : Nat, M i j = (k : Rat)}) : Rat) := by
  intro t hnt
  exact ehrhart_macdonald_birkhoff_pos n hn p hp t (by omega)
