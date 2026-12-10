-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.corollary_4_2_2_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:32:30.486059+00:00
-- url     : https://prove2.me/submissions/77525e1d-9dc2-42e5-81f7-761b3345ad8b

import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_14.hex_4c.Def_RamanujanLostNotebook_PartI_ch04_ch04U
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.corollary_4_2_2_b`

Title: Zero u coefficient at index 8.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Corollary 4.2.2, p. 113.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution  :
    ch04U 8 = 0 := by
  let X : Polynomial ℤ := Polynomial.X
  have hI : Finset.Icc (1 : ℕ) 8 = ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ) := by decide
  have hRange : Finset.range (8 + 1) =
      ({0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ) := by decide
  let A2 : Polynomial ℤ := 1 + X ^ 2 + X ^ 4 + X ^ 6 + X ^ 8 + X ^ 10 + X ^ 12 + X ^ 14 + X ^ 16
  let B2 : Polynomial ℤ := 1 + X ^ 2 + X ^ 4 + X ^ 6 + X ^ 8
  let A3 : Polynomial ℤ := 1 + X ^ 3 + X ^ 6 + X ^ 9 + X ^ 12 + X ^ 15 + X ^ 18 + X ^ 21 + X ^ 24
  let B3 : Polynomial ℤ := 1 + X ^ 3 + X ^ 6
  let A7 : Polynomial ℤ := 1 + X ^ 7 + X ^ 14 + X ^ 21 + X ^ 28 + X ^ 35 + X ^ 42 + X ^ 49 + X ^ 56
  let B7 : Polynomial ℤ := 1 + X ^ 7
  let A8 : Polynomial ℤ := 1 + X ^ 8 + X ^ 16 + X ^ 24 + X ^ 32 + X ^ 40 + X ^ 48 + X ^ 56 + X ^ 64
  let B8 : Polynomial ℤ := 1 + X ^ 8
  -- Identify the exact product before truncating any individual factor.
  have hprod : ch04ProductTrunc true 8 = (1 - X) * A2 * A3 * (1 - X ^ 4) * (1 - X ^ 6) * A7 * A8 := by
    norm_num [ch04ProductTrunc, hI, hRange, Finset.prod_insert,
      Finset.sum_insert, A2, A3, A7, A8, X] <;> first | ac_rfl | ring
  -- Differences divisible by X^9 stay divisible by X^9 under multiplication.
  have hself (P : Polynomial ℤ) : ∃ R : Polynomial ℤ, P = P + X ^ 9 * R := by
    exact ⟨0, by simp⟩
  have hmul {A B C D : Polynomial ℤ}
      (hA : ∃ R : Polynomial ℤ, A = C + X ^ 9 * R)
      (hB : ∃ R : Polynomial ℤ, B = D + X ^ 9 * R) :
      ∃ R : Polynomial ℤ, A * B = C * D + X ^ 9 * R := by
    obtain ⟨U, hU⟩ := hA
    obtain ⟨V, hV⟩ := hB
    refine ⟨C * V + U * D + X ^ 9 * U * V, ?_⟩
    rw [hU, hV]
    ring
  have h2 : ∃ R : Polynomial ℤ, A2 = B2 + X ^ 9 * R := by
    refine ⟨X + X ^ 3 + X ^ 5 + X ^ 7, ?_⟩
    dsimp only [A2, B2]
    ring
  have h3 : ∃ R : Polynomial ℤ, A3 = B3 + X ^ 9 * R := by
    refine ⟨1 + X ^ 3 + X ^ 6 + X ^ 9 + X ^ 12 + X ^ 15, ?_⟩
    dsimp only [A3, B3]
    ring
  have h7 : ∃ R : Polynomial ℤ, A7 = B7 + X ^ 9 * R := by
    refine ⟨X ^ 5 + X ^ 12 + X ^ 19 + X ^ 26 + X ^ 33 + X ^ 40 + X ^ 47, ?_⟩
    dsimp only [A7, B7]
    ring
  have h8 : ∃ R : Polynomial ℤ, A8 = B8 + X ^ 9 * R := by
    refine ⟨X ^ 7 + X ^ 15 + X ^ 23 + X ^ 31 + X ^ 39 + X ^ 47 + X ^ 55, ?_⟩
    dsimp only [A8, B8]
    ring
  obtain ⟨R, hR⟩ :=
    hmul (hmul (hmul (hmul (hmul (hmul (hself (1 - X)) h2) h3)
      (hself (1 - X ^ 4))) (hself (1 - X ^ 6))) h7) h8
  have hsmall : (1 - X) * B2 * B3 * (1 - X ^ 4) * (1 - X ^ 6) * B7 * B8 =
      1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 +
        X ^ 9 * (-1 + X - X ^ 2 - X ^ 3 + X ^ 4 - X ^ 5 + X ^ 6 - X ^ 7 - X ^ 10 + X ^ 12 + X ^ 15 - X ^ 16 + X ^ 17 - X ^ 18 + X ^ 19 + X ^ 20 - X ^ 21 + X ^ 22 - X ^ 24 + X ^ 25 - X ^ 26 + X ^ 27 - X ^ 29 + X ^ 30 - X ^ 31) := by
    dsimp only [B2, B3, B7, B8]
    ring
  unfold ch04U
  rw [hprod, hR, hsmall]
  norm_num [X, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
    Polynomial.coeff_X, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow]
