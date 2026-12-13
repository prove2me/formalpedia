-- Prove2me | solution 1 for MagicSquares.TypeP.corner_lemma
-- status  : ACCEPTED   (prove)
-- author  : @Yuxuan Xu
-- created : 2026-12-13T14:19:58.550134+00:00
-- url     : https://prove2.me/submissions/b8ccb6d2-bb7a-42f3-bd17-c54a6f1d753f

import Definitions.hex_fa.hex_2a.Def_LorchTypeP

/-!
# Lorch, Lemma 2.1 (the corner relation)

Milestone `MagicSquares.TypeP.corner_lemma`
(Prove2Me id `d8aeef4f-e27c-529f-8e25-ae116cd6832e`), file `Theorems/Corner_lemma.lean`.

If every `p × p` window of an array `A : ℕ → ℕ → ℕ` whose row start `i` satisfies
`i + p ≤ m*p + 1` and whose column start `j` satisfies `j + p ≤ nn*p + 1` has the same
sum `C`, then the four corner entries of the `m*p × nn*p` rectangle satisfy the
additive corner identity

`A 0 0 + A (m*p) (nn*p) = A 0 (nn*p) + A (m*p) 0`.

The proof has two layers.

* `corner_of_step` is pure abelian-group combinatorics: if the `p`-step cross
  differences `b i j + b (i+p) (j+p) - b (i+p) j - b i (j+p)` vanish on the grid
  `i + p ≤ m*p`, `j + p ≤ nn*p`, then the corner identity holds.  The cross difference
  is `p`-periodic in the first variable (`D`), hence summing it along the
  `p`-lattice in the second variable (`E`) relates the two opposite corners.
* the single-step cross-difference relation is extracted from the hypothesis `h` by
  inclusion–exclusion of the four overlapping windows with top-left corners
  `(i,j)`, `(i+1,j)`, `(i,j+1)`, `(i+1,j+1)`; after cancelling the interior rows the
  block difference becomes a row difference, which is a telescoping sum.

All cancellations happen in `ℤ`.  The only `ℕ` steps are the final
`Nat.cast_injective`, and the index arithmetic `i + 1 + a = i + a + 1`,
`(l+1)*p = l*p + p` is discharged by `omega`/`Nat.succ_mul`; at no point is
truncated natural subtraction used, so nothing depends on `p` dividing anything.
-/

open Finset

variable {p : ℕ}

/-- Telescoping a sum of consecutive differences in `ℤ`. -/
private lemma tel (F : ℕ → ℤ) :
    ∀ k : ℕ, (∑ a ∈ range k, (F a - F (a + 1))) = F 0 - F k
  | 0 => by simp
  | k + 1 => by
      rw [sum_range_succ, tel F k]
      ring

/-- Telescoping a sum of consecutive differences, with the index shifted by `i`. -/
private lemma tel_shift (F : ℕ → ℤ) (i k : ℕ) :
    F i - F (i + k) = ∑ a ∈ range k, (F (i + a) - F (i + a + 1)) := by
  have h := tel (fun a => F (i + a)) k
  simp only [Nat.add_zero] at h
  exact h.symm

/-- The array `A` read in `ℤ`. -/
private def up (A : ℕ → ℕ → ℕ) (i j : ℕ) : ℤ := (A i j : ℤ)

/-- Sum of the `p` entries of row `x` starting at column `y`. -/
private def RowSum (b : ℕ → ℕ → ℤ) (p : ℕ) (x y : ℕ) : ℤ :=
  ∑ c ∈ range p, b x (y + c)

/-- Sum of the `p × p` window with top left corner `(i, j)`. -/
private def BlkSum (b : ℕ → ℕ → ℤ) (p : ℕ) (i j : ℕ) : ℤ :=
  ∑ a ∈ range p, ∑ c ∈ range p, b (i + a) (j + c)

private lemma BlkSum_eq (b : ℕ → ℕ → ℤ) (p i j : ℕ) :
    BlkSum b p i j = ∑ a ∈ range p, RowSum b p (i + a) j := rfl

/-- A block sum shifted by one row is the sum of the row sums shifted by one. -/
private lemma BlkSum_succ_row (b : ℕ → ℕ → ℤ) (p i j : ℕ) :
    BlkSum b p (i + 1) j = ∑ a ∈ range p, RowSum b p (i + a + 1) j := by
  rw [BlkSum_eq]
  exact Finset.sum_congr rfl (fun a _ => by rw [show i + 1 + a = i + a + 1 from by omega])

/-- The difference of two vertically adjacent block sums telescopes to the difference
of the two extreme row sums. -/
private lemma blk_diff (b : ℕ → ℕ → ℤ) (p i j : ℕ) :
    BlkSum b p i j - BlkSum b p (i + 1) j
      = RowSum b p i j - RowSum b p (i + p) j := by
  rw [BlkSum_eq, BlkSum_succ_row, ← Finset.sum_sub_distrib]
  exact (tel_shift (fun x => RowSum b p x j) i p).symm

/-- The difference of the row sums in two adjacent columns telescopes along the row. -/
private lemma row_diff (b : ℕ → ℕ → ℤ) (p x y : ℕ) :
    RowSum b p x y - RowSum b p x (y + 1) = b x y - b x (y + p) := by
  have h' : RowSum b p x (y + 1) = ∑ c ∈ range p, b x (y + c + 1) := by
    rw [RowSum]
    exact Finset.sum_congr rfl (fun c _ => by rw [show y + 1 + c = y + c + 1 from by omega])
  rw [RowSum, h', ← Finset.sum_sub_distrib]
  exact (tel_shift (fun t => b x t) y p).symm

/-- Abelian-group core: vanishing `p`-step cross differences on the `m*p × nn*p` grid
force the corner identity. -/
private lemma corner_of_step (b : ℕ → ℕ → ℤ) (p : ℕ) {m nn : ℕ}
    (hstep : ∀ i j : ℕ, i + p ≤ m * p → j + p ≤ nn * p →
      b i j + b (i + p) (j + p) = b (i + p) j + b i (j + p)) :
    b 0 0 + b (m * p) (nn * p) = b 0 (nn * p) + b (m * p) 0 := by
  -- `D`: the vertical difference in the second variable at row `k*p` is independent of `k`
  have D : ∀ k : ℕ, k ≤ m → ∀ l : ℕ, l + 1 ≤ nn →
      b (k * p) (l * p) - b (k * p) ((l + 1) * p) = b 0 (l * p) - b 0 ((l + 1) * p) := by
    intro k
    induction k with
    | zero => intro _ l _; simp
    | succ k ih =>
      intro hk l hl
      have h1 : k * p + p ≤ m * p := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right p hk
      have h2 : l * p + p ≤ nn * p := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right p hl
      have hs := hstep (k * p) (l * p) h1 h2
      have hi := ih (Nat.le_of_succ_le hk) l hl
      simp only [Nat.succ_mul] at hi ⊢
      linarith
  -- `E`: telescoping `D` along the `p`-lattice in the second variable
  have E : ∀ k : ℕ, k ≤ m → ∀ l : ℕ, l ≤ nn →
      b (k * p) 0 - b (k * p) (l * p) = b 0 0 - b 0 (l * p) := by
    intro k hk l hl
    have key1 : (∑ s ∈ range l, (b (k * p) (s * p) - b (k * p) ((s + 1) * p)))
        = b (k * p) 0 - b (k * p) (l * p) := by
      simpa using tel (fun s => b (k * p) (s * p)) l
    have key2 : (∑ s ∈ range l, (b (k * p) (s * p) - b (k * p) ((s + 1) * p)))
        = b 0 0 - b 0 (l * p) := by
      have hcongr : (∑ s ∈ range l, (b (k * p) (s * p) - b (k * p) ((s + 1) * p)))
          = ∑ s ∈ range l, (b 0 (s * p) - b 0 ((s + 1) * p)) := by
        refine Finset.sum_congr rfl (fun s hs => ?_)
        have hs' : s + 1 ≤ nn := by
          have : s < l := Finset.mem_range.mp hs
          omega
        exact D k hk s hs'
      rw [hcongr]
      simpa using tel (fun s => b 0 (s * p)) l
    rw [← key1, key2]
  have h := E m le_rfl nn le_rfl
  linarith

/-- **Lorch, Lemma 2.1.** Constant `p × p` window sums on a rectangle force the corner
identity. -/
theorem solution {m nn C : ℕ} (hp : 0 < p) (A : ℕ → ℕ → ℕ)
    (h : ∀ i j : ℕ, i + p ≤ m * p + 1 → j + p ≤ nn * p + 1 →
      ∑ a ∈ range p, ∑ b ∈ range p, A (i + a) (j + b) = C) :
    A 0 0 + A (m * p) (nn * p) = A 0 (nn * p) + A (m * p) 0 := by
  -- `hp` is not needed by the argument below; the identity also holds for `p = 0`,
  -- where both sides are the single entry `A 0 0`.  It is kept as in the source.
  have _hpne : p ≠ 0 := Nat.pos_iff_ne_zero.mp hp
  -- Step 1: single-step cross-difference relation, by inclusion–exclusion of four windows
  have hstep : ∀ i j : ℕ, i + p ≤ m * p → j + p ≤ nn * p →
      up A i j + up A (i + p) (j + p) = up A (i + p) j + up A i (j + p) := by
    intro i j hi hj
    have hb : ∀ x y : ℕ, x + p ≤ m * p + 1 → y + p ≤ nn * p + 1 →
        BlkSum (up A) p x y = (C : ℤ) := by
      intro x y hx hy
      have hc : ((∑ a ∈ range p, ∑ c ∈ range p, A (x + a) (y + c) : ℕ) : ℤ) = (C : ℤ) := by
        rw [h x y hx hy]
      simpa [BlkSum, up] using hc
    have e1 := blk_diff (up A) p i j
    have e2 := blk_diff (up A) p i (j + 1)
    have f1 := row_diff (up A) p i j
    have f2 := row_diff (up A) p (i + p) j
    have b1 := hb i j (by omega) (by omega)
    have b2 := hb (i + 1) j (by omega) (by omega)
    have b3 := hb i (j + 1) (by omega) (by omega)
    have b4 := hb (i + 1) (j + 1) (by omega) (by omega)
    simp only [up] at f1 f2 ⊢
    linarith
  -- Step 2: propagate the cross-difference relation to the far corner
  have hgoal : up A 0 0 + up A (m * p) (nn * p) = up A 0 (nn * p) + up A (m * p) 0 :=
    corner_of_step (up A) p hstep
  -- Step 3: return to `ℕ`
  have hcast : ((A 0 0 + A (m * p) (nn * p) : ℕ) : ℤ)
      = ((A 0 (nn * p) + A (m * p) 0 : ℕ) : ℤ) := by
    push_cast
    simpa [up] using hgoal
  exact Nat.cast_injective hcast
