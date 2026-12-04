-- Prove2me | Theorems.hex_18.hex_ab.Thm_MinModulusMission_crossing_set_pair_blocking_bound_without_singletons
-- name    : MinModulusMission.crossing_set_pair_blocking_bound_without_singletons
-- status  : Proved
-- author  : @jarfo
-- created : 2026-10-15T21:11:59.367223+00:00
-- url     : https://prove2.me/theorems/18abbb6d-ab8c-4a73-a828-240f66d3f142
-- title:
--   Crossing set pairs without singleton positive supports block at most 100/107 of the cube
-- statement:
--   Let $F$ be a finite family of disjoint pairs $(P,Q)$ of subsets of a $t$-element set. Suppose $|P|\ge2$, $|Q|\le|P|+1$, and, for distinct pairs $r,s$, $|P_r|-|Q_r|\le|P_s|-|Q_s|$ implies $Q_r\cap P_s\ne\varnothing$. A cube row is blocked if it contains some $P$ and avoids its paired $Q$. Then $107$ times the number of blocked rows is at most $100\cdot2^t$.
--
--   This strengthens the earlier $384/397$ bound under the additional exclusion of singleton positive supports. It does not establish the missing singleton branch or the unrestricted five-cycle case.
-- source:
--   New complete wider-window proof, 2026-10-15. Uses exact rational Bernstein certificates, an eighth-power exponential bound and a Bernoulli tail. Reuses the generic mass, product-volume and finite cube-count arguments from the previously accepted Lemma B proof. All required helpers are inlined; no platform theorem is assumed.

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic

theorem MinModulusMission.crossing_set_pair_blocking_bound_without_singletons (t : ℕ)
    (F : Finset (Finset (Fin t) × Finset (Fin t)))
    (hF : ∀ r ∈ F, Disjoint r.1 r.2 ∧ 2 ≤ r.1.card ∧ r.2.card ≤ r.1.card + 1)
    (hcross : ∀ r ∈ F, ∀ r' ∈ F, r ≠ r' →
      (r.1.card : ℤ) - r.2.card ≤ (r'.1.card : ℤ) - r'.2.card → (r.2 ∩ r'.1).Nonempty) :
    107 * ((Finset.univ : Finset (Finset (Fin t))).filter
      (fun p => ∃ r ∈ F, r.1 ⊆ p ∧ Disjoint r.2 p)).card ≤ 100 * 2 ^ t  := by sorry
