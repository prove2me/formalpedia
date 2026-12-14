-- Prove2me | solution 1 for DilatableEntropy.dge_eq_dilatedEntropy
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:42:57.237791+00:00
-- url     : https://prove2.me/submissions/6e6b034d-e3fc-4ee8-aca6-cf074be39db5

import Mathlib
import Definitions.hex_4a.hex_19.Def_DilatableEntropy_seqFormPolytope
import Definitions.hex_5a.hex_ac.Def_DilatableEntropy_dge
import Definitions.hex_7c.hex_dd.Def_DilatableEntropy_dilatedEntropy

open DilatableEntropy

/-- Dilatability (Farina, Kroer, Sandholm, arXiv:2105.12954v2, Theorem 3): the dilatable global
entropy and the dilated entropy with weights `γ` coincide on the sequence-form polytope. -/
theorem solution (P : SeqDecisionProblem) :
    ∀ x ∈ seqFormPolytope P, dge P x = dilatedEntropy P x := by
  intro x hx
  obtain ⟨hnn, h1, hflow⟩ := hx
  -- The weight of a nonempty sequence `ja` is `γ_j - ∑_{j' ∈ C_{ja}} γ_{j'}`.
  have hw : ∀ (j : P.J) (a : P.A j),
      weight P (some ⟨j, a⟩) = gamma P j - ∑ j' ∈ children P (some ⟨j, a⟩), gamma P j' :=
    fun _ _ => rfl
  -- Step 1: splitting the logarithm of the ratio `x_{ja} / x_{p_j}`.
  have hterm : ∀ (j : P.J) (a : P.A j),
      x (some ⟨j, a⟩) * Real.log (x (some ⟨j, a⟩) / x (P.parent j))
        = x (some ⟨j, a⟩) * Real.log (x (some ⟨j, a⟩))
          - x (some ⟨j, a⟩) * Real.log (x (P.parent j)) := by
    intro j a
    by_cases hz : x (some ⟨j, a⟩) = 0
    · rw [hz, zero_mul, zero_mul, zero_mul, sub_zero]
    · -- If `x_{ja} ≠ 0` then `x_{p_j} ≠ 0`, by the flow constraint and nonnegativity.
      have hp : x (P.parent j) ≠ 0 := by
        intro hp0
        apply hz
        have hsum := hflow j
        rw [hp0] at hsum
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hnn _)).1 hsum a (Finset.mem_univ a)
      rw [Real.log_div hz hp, mul_sub]
  -- Step 2: the local term at a decision point `j`, using the flow constraint.
  have hlocal : ∀ j : P.J,
      ∑ a : P.A j, x (some ⟨j, a⟩) * Real.log (x (some ⟨j, a⟩) / x (P.parent j))
        = ∑ a : P.A j, x (some ⟨j, a⟩) * Real.log (x (some ⟨j, a⟩))
          - x (P.parent j) * Real.log (x (P.parent j)) := by
    intro j
    rw [Finset.sum_congr rfl (fun a _ => hterm j a), Finset.sum_sub_distrib, ← Finset.sum_mul,
      hflow j]
  -- Step 3: a sum over pairs (nonempty sequence, child of that sequence) is a sum over the child.
  have hreindex : ∑ j : P.J, ∑ a : P.A j, ∑ j' ∈ children P (some ⟨j, a⟩),
        gamma P j' * (x (some ⟨j, a⟩) * Real.log (x (some ⟨j, a⟩)))
      = ∑ j' : P.J, gamma P j' * (x (P.parent j') * Real.log (x (P.parent j'))) := by
    -- Group the right-hand side by the value of the parent sequence.
    have hfib := Finset.sum_fiberwise (Finset.univ : Finset P.J) P.parent
      (fun j' => gamma P j' * (x (P.parent j') * Real.log (x (P.parent j'))))
    rw [← hfib, Fintype.sum_option, Fintype.sum_sigma]
    -- The fibre over the empty sequence contributes `x_∅ log x_∅ = 0`.
    have hnone : ∑ j' ∈ Finset.univ.filter (fun j' => P.parent j' = none),
        gamma P j' * (x (P.parent j') * Real.log (x (P.parent j'))) = 0 := by
      apply Finset.sum_eq_zero
      intro j' hj'
      rw [(Finset.mem_filter.1 hj').2, h1, Real.log_one, mul_zero, mul_zero]
    rw [hnone, zero_add]
    -- On the fibre over `ja` the parent sequence is `ja`.
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro a _
    unfold children
    apply Finset.sum_congr rfl
    intro j' hj'
    rw [(Finset.mem_filter.1 hj').2]
  -- Step 4: the entropy part of the dilatable global entropy.
  have hL : ∑ j : P.J, ∑ a : P.A j,
        weight P (some ⟨j, a⟩) * x (some ⟨j, a⟩) * Real.log (x (some ⟨j, a⟩))
      = ∑ j : P.J, gamma P j * ∑ a : P.A j, x (some ⟨j, a⟩) * Real.log (x (some ⟨j, a⟩))
        - ∑ j : P.J, gamma P j * (x (P.parent j) * Real.log (x (P.parent j))) := by
    rw [← hreindex, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [hw, ← Finset.sum_mul]
    ring
  -- Step 5: the dilated entropy without its root term.
  have hR : ∑ j : P.J, gamma P j * (x (P.parent j) * Real.log (Fintype.card (P.A j))
        + ∑ a : P.A j, x (some ⟨j, a⟩) * Real.log (x (some ⟨j, a⟩) / x (P.parent j)))
      = ∑ j : P.J, gamma P j * x (P.parent j) * Real.log (Fintype.card (P.A j))
        + (∑ j : P.J, gamma P j * ∑ a : P.A j, x (some ⟨j, a⟩) * Real.log (x (some ⟨j, a⟩))
          - ∑ j : P.J, gamma P j * (x (P.parent j) * Real.log (x (P.parent j)))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hlocal j]
    ring
  -- Step 6: both root terms vanish because `x_∅ = 1`; the rest agrees by Steps 4 and 5.
  unfold dge dilatedEntropy
  rw [hL, hR, h1, Real.log_one, mul_zero, mul_zero, zero_add, zero_add]
  ring
