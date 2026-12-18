-- Prove2me | solution 1 for TuzaBelowEightThirds.Tuza.Counts.private_bound
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:01:03.138272+00:00
-- url     : https://prove2.me/submissions/bc81535a-9571-4a48-b2f0-bcd4611fa951

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Definitions.hex_c7.hex_0a.Def_TuzaBelowEightThirds_Tuza

namespace TuzaBelowEightThirds

namespace Tuza

variable {I R : Type} [DecidableEq I] [Fintype I] [Fintype R]


/-- Paired sums over the same cube of configurations, with no independence
assumption between rows. -/
theorem row_sum (r : Row I) : ∑ w, r.loss w ≤ 0 := by
  cases r with
  | fixed n =>
    apply Finset.sum_nonpos
    intro w _
    simp only [Row.loss, Row.free, Row.occ]
    split_ifs <;> omega
  | one n hn i a =>
    let g := Row.loss (Row.one n hn i a)
    have bound : ∑ w, (g w + g (toggle i w)) ≤ 0 := by
      apply Finset.sum_nonpos
      intro w _
      rcases hn with rfl | rfl <;> cases a <;> cases hw : w i <;>
        simp [g, Row.loss, Row.occ, Row.free, toggle, hw]
    rw [Finset.sum_add_distrib, Equiv.sum_comp] at bound
    change ∑ w, g w ≤ 0
    omega
  | two i j h a b =>
    let g := Row.loss (Row.two i j h a b)
    have bound : ∑ w, (g w + g (toggle i w) + g (toggle j w) +
        g (toggle i (toggle j w))) ≤ 0 := by
      apply Finset.sum_nonpos
      intro w _
      cases a <;> cases b <;> cases hi : w i <;> cases hj : w j <;>
        simp [g, Row.loss, Row.occ, Row.free, toggle, h, Ne.symm h, hi, hj]
    have dbl : ∑ w, g (toggle i (toggle j w)) = ∑ w, g w :=
      (Equiv.sum_comp (toggle j) (fun w => g (toggle i w))).trans (Equiv.sum_comp (toggle i) g)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      dbl, Equiv.sum_comp, Equiv.sum_comp] at bound
    change ∑ w, g w ≤ 0
    omega

theorem choose_switch (rows : R → Row I) :
    ∃ w : I → Bool, ∑ r, (rows r).loss w ≤ 0 := by
  by_contra h
  have pos : 0 < ∑ w, ∑ r, (rows r).loss w := by
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro w _
    exact lt_of_not_ge fun hw => h ⟨w, hw⟩
  rw [Finset.sum_comm] at pos
  exact (not_lt_of_ge (Finset.sum_nonpos fun r _ => row_sum (rows r))) pos


namespace Counts

variable (c : Counts)


end Counts

end Tuza

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.Tuza TuzaBelowEightThirds.Tuza.Counts
variable {I R : Type} [DecidableEq I] [Fintype I] [Fintype R]
variable (c : Counts)

theorem solution (b lam_safe v_T_ex : ℤ) (rows : R → Row I)
    (data : ∀ w, Census c b lam_safe v_T_ex rows w) :
    0 ≤ c.B ∧ 2*(b + lam_safe) ≤ c.V + v_T_ex + c.j + 5*c.B - 5*c.eta := by
  obtain ⟨w, hw⟩ := choose_switch rows
  let z := data w
  simp only [Row.loss, Finset.sum_sub_distrib] at hw
  have full : z.c3 ≤ c.B := by
    unfold B eta d
    linarith only [z.marked, z.occupied]
  have singles : (∑ r, (if (rows r).occ w = 1 then (1 : ℤ) else 0)) ≤
      c.j + c.B - 5*c.eta + z.c3 := by
    unfold B eta d
    linarith only [z.occupied, z.paired, z.regional]
  exact ⟨le_trans z.full_nonneg full, by
    linarith only [hw, z.complement, z.subset_full, singles, full]⟩
