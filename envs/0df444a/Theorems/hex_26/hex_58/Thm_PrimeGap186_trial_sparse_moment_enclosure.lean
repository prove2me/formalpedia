-- Prove2me | Theorems.hex_26.hex_58.Thm_PrimeGap186_trial_sparse_moment_enclosure
-- name    : PrimeGap186.trial_sparse_moment_enclosure
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T14:12:21.686488+00:00
-- url     : https://prove2.me/theorems/2658f140-56a3-5e30-94ba-93cb5f7fc4d0
-- title:
--   Integer certificates for sparse angular moment recurrences
-- statement:
--   For any grid size and positive fixed-point scale, suppose the initial one-cell powers are enclosed, and a selected family of rows contains the needed dependencies. Each nonempty signature can designate any exponent. If the stored integer endpoints satisfy the local convolution inequalities with outward rounding, they enclose every selected real moment at every retained radius.
-- source:
--   Logarithmic moment bounds for the prime gap 186 mission. https://prove2.me/theorems/df8870c2-23d3-5e2b-a33e-f2dc242baf31 . Uses the trial normalization of OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open Set

namespace PrimeGap186

theorem trial_sparse_moment_enclosure (N S : ℕ) (hS : 0 < S) (a t : Fin N → ℝ)
    (l u : Fin N → ℕ → ℕ) (L U : ℕ → ℕ → Multiset ℕ → ℕ)
    (useRow : ℕ → Multiset ℕ → Prop) :
    let M := fun n => Nat.rec (motive := fun _ => ℕ → Multiset ℕ → ℝ)
        (fun r s => if r = 0 then (s.map (fun _ => (0:ℝ))).prod else 0)
        (fun _ m r s => ∑ j : Fin N with j.val ≤ r, a j *
          (s.antidiagonal.map (fun p =>
            (p.1.map (fun v => t j ^ v)).prod * m (r - j.val) p.2)).sum) n
    let C := fun (b : Fin N → ℕ → ℕ) (m : ℕ → Multiset ℕ → ℕ) (r e : ℕ) (s : Multiset ℕ) =>
      ∑ j : Fin N with j.val ≤ r,
        (s.antidiagonal.map (fun p => b j (e+p.1.sum) * m (r-j.val) p.2)).sum
    (∀ j v, (l j v : ℝ) ≤ S*(a j * t j ^ v) ∧ (S:ℝ)*(a j * t j ^ v) ≤ u j v) →
    (∀ s, useRow 1 s → ∀ r : Fin N,
      L 1 r.val s ≤ l r s.sum ∧ u r s.sum ≤ U 1 r.val s) →
    (∀ d s, 0 < d → useRow (d+1) s → ∃ (e : ℕ) (b : Multiset ℕ) (w : ℕ),
      ((s = 0 ∧ e = 0 ∧ b = 0 ∧ w = 1) ∨ (s = e ::ₘ b ∧ w = d+1)) ∧
      (∀ p ∈ b.antidiagonal, useRow d p.2) ∧
      ∀ r < N, L (d+1) r s ≤ (w*C l (L d) r e b)/S ∧
        (w*C u (U d) r e b+S-1)/S ≤ U (d+1) r s) →
    ∀ d s, 0 < d → useRow d s → ∀ r < N,
      (L d r s : ℝ) ≤ S*M d r s ∧ (S:ℝ)*M d r s ≤ U d r s := by sorry

end PrimeGap186
