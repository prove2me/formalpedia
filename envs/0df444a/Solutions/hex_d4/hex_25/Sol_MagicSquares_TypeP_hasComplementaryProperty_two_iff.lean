-- Prove2me | solution 1 for MagicSquares.TypeP.hasComplementaryProperty_two_iff
-- status  : ACCEPTED   (prove)
-- author  : @Yuxuan Xu
-- created : 2026-12-13T14:03:30.657474+00:00
-- url     : https://prove2.me/submissions/0d237ea4-7c07-448a-bd2c-0af9782cb0a3

/-
  Mission: `lorch_type_p` — milestone target 2
  `MagicSquares.TypeP.hasComplementaryProperty_two_iff`
  (theorem id `d425a20d-c65b-5979-8fc5-50156f1c235e`)

  Source: John Lorch, *Linear Type-p Most-Perfect Squares*, arXiv:1712.09600v1, §1(i).

  For `p = 2` the complementary property of the definition module reads

      2 * (∑ k ∈ range 2, M (cyc (i + k * (n/2))) (cyc (j + k * (n/2)))) = 2 * (n^2 - 1),

  and the sum over `Finset.range 2` has exactly two terms, `k = 0` and `k = 1`,
  i.e. `M (cyc i) (cyc j) + M (cyc (i + n/2)) (cyc (j + n/2))`.  The only
  arithmetic content is cancelling the common factor `2` in `ℕ`, which is
  legitimate because multiplication by the positive numeral `2` is
  cancellative on `ℕ`.  Hence no case analysis on `n` (and no interaction with
  the truncated subtraction `n ^ 2 - 1`) is required.

  The file contains no placeholders and no unsafe decision procedure; the only
  axioms are Lean's three standard ones (`propext`, `Classical.choice`,
  `Quot.sound`), as reported by `#print axioms solution`.
-/
import Definitions.hex_fa.hex_2a.Def_LorchTypeP

set_option autoImplicit false

open MagicSquares MagicSquares.TypeP

namespace LorchTypeP

/-- The `Finset.range 2` sum occurring in the complementary property, written out
as the two summands `k = 0` and `k = 1`.

Conventionally reusable: the same expansion is needed for every `p = 2`
specialisation of a `range p` sum in this mission (e.g. the `2 × 2` block
property milestone), so it is stated for an arbitrary square `M`. -/
theorem sum_range_two_block (n : ℕ) [NeZero n] (M : Square n ℕ) (i j : ℕ) :
    (∑ k ∈ Finset.range 2, M (cyc (i + k * (n / 2))) (cyc (j + k * (n / 2)))) =
      M (cyc i) (cyc j) + M (cyc (i + n / 2)) (cyc (j + n / 2)) := by
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp

end LorchTypeP

/-- **Milestone (`hasComplementaryProperty_two_iff`).**

For `p = 2`, `M` has the complementary property in Lorch's sense exactly when
every two entries of `M` separated by the half-period `(n / 2, n / 2)` — the
indices being read cyclically modulo `n`, for *all* natural shifts `i, j`, not
just canonical representatives — sum to `n ^ 2 - 1`. -/
theorem solution {n : ℕ} [NeZero n] (M : Square n ℕ) :
    HasComplementaryProperty (n := n) 2 M ↔
      ∀ i j : ℕ,
        M (cyc i) (cyc j) + M (cyc (i + n / 2)) (cyc (j + n / 2)) = n ^ 2 - 1 := by
  unfold HasComplementaryProperty
  have key : ∀ i j : ℕ,
      2 * (∑ k ∈ Finset.range 2, M (cyc (i + k * (n / 2))) (cyc (j + k * (n / 2)))) =
        2 * (M (cyc i) (cyc j) + M (cyc (i + n / 2)) (cyc (j + n / 2))) :=
    fun i j => by rw [LorchTypeP.sum_range_two_block]
  constructor
  · intro h i j
    have h' := h i j
    rw [key i j] at h'
    exact Nat.mul_left_cancel (by norm_num : 0 < 2) h'
  · intro h i j
    rw [key i j, h i j]

/- Literal target-type check, reproducing `Theorems/Complementary_two_iff.lean`
verbatim (including its enclosing namespaces and the unused `p` variable). -/
namespace MagicSquares
namespace TypeP

variable {n p : ℕ}

example [NeZero n] (M : Square n ℕ) :
    HasComplementaryProperty (n := n) 2 M ↔
      ∀ i j : ℕ, M (cyc i) (cyc j) + M (cyc (i + n / 2)) (cyc (j + n / 2)) = n ^ 2 - 1 :=
  solution M

end TypeP
end MagicSquares

#print axioms solution
