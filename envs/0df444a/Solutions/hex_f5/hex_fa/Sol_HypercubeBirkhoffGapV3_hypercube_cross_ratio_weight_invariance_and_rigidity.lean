-- Prove2me | solution 1 for HypercubeBirkhoffGapV3.hypercube_cross_ratio_weight_invariance_and_rigidity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:32:27.191574+00:00
-- url     : https://prove2.me/submissions/38c5cb98-4685-40cb-8b15-a76537927246

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ
import Theorems.hex_15.hex_a4.Thm_HypercubeBirkhoffGapV3_sumFin_lt_sumFin

open HypercubeBirkhoffGapV3

theorem solution
    (L : Nat) (σ σ' τ τ' : Nat → Int)
    (hσ  : ∀ j, j < L → σ j = 1 ∨ σ j = -1)
    (hσ' : ∀ j, j < L → σ' j = 1 ∨ σ' j = -1)
    (hτ  : ∀ j, j < L → τ j = 1 ∨ τ j = -1)
    (hτ' : ∀ j, j < L → τ' j = 1 ∨ τ' j = -1) :
    -- 1. Exact weight cancellation identity for any weights w1, w2 and kernel entries k11, k12, k21, k22
    (∀ w1 w2 k11 k12 k21 k22 : Int,
      (w1 * k11) * (w2 * k22) * (k12 * k21) = (w1 * k12) * (w2 * k21) * (k11 * k22)) ∧
    -- 2. Universal bounds -4*L <= crossExp <= 4*L
    (-4 * (L : Int) ≤ hypercubeCrossExp σ σ' τ τ' L ∧ hypercubeCrossExp σ σ' τ τ' L ≤ 4 * (L : Int)) ∧
    -- 3. Exact antipodal attainment
    hypercubeCrossExp σ (fun j => -σ j) σ (fun j => -σ j) L = 4 * (L : Int) ∧
    -- 4. Rigidity: crossExp = 4*L forces σ' = -σ, τ = σ, τ' = -σ at every coordinate j < L!
    (hypercubeCrossExp σ σ' τ τ' L = 4 * (L : Int) →
      ∀ j, j < L → σ' j = -σ j ∧ τ j = σ j ∧ τ' j = -σ j) := by
  have hterm_bounds : ∀ j, j < L →
      -4 ≤ (σ j - σ' j) * (τ j - τ' j) ∧ (σ j - σ' j) * (τ j - τ' j) ≤ 4 := by
    intro j hj
    rcases hσ j hj with h1 | h1 <;> rcases hσ' j hj with h2 | h2 <;>
      rcases hτ j hj with h3 | h3 <;> rcases hτ' j hj with h4 | h4 <;>
      rw [h1, h2, h3, h4] <;> omega
  have hterm_rigid : ∀ j, j < L →
      (σ j - σ' j) * (τ j - τ' j) = 4 → σ' j = -σ j ∧ τ j = σ j ∧ τ' j = -σ j := by
    intro j hj heq
    rcases hσ j hj with h1 | h1 <;> rcases hσ' j hj with h2 | h2 <;>
      rcases hτ j hj with h3 | h3 <;> rcases hτ' j hj with h4 | h4 <;>
      rw [h1, h2, h3, h4] at heq ⊢ <;> omega
  refine ⟨fun _ _ _ _ _ _ => by grind, ?_, ?_, ?_⟩
  · have haux : ∀ m, m ≤ L →
        -4 * (m : Int) ≤ hypercubeCrossExp σ σ' τ τ' m ∧ hypercubeCrossExp σ σ' τ τ' m ≤ 4 * (m : Int) := by
      intro m hm
      induction m with
      | zero => simp [hypercubeCrossExp, sumFin]
      | succ m ih =>
        have ⟨hlo, hhi⟩ := ih (by omega)
        have ⟨tlo, thi⟩ := hterm_bounds m (by omega)
        unfold hypercubeCrossExp at *
        simp only [sumFin]
        omega
    exact haux L (Nat.le_refl L)
  · have haux : ∀ m, m ≤ L →
        hypercubeCrossExp σ (fun j => -σ j) σ (fun j => -σ j) m = 4 * (m : Int) := by
      intro m hm
      induction m with
      | zero => simp [hypercubeCrossExp, sumFin]
      | succ m ih =>
        unfold hypercubeCrossExp at *
        simp only [sumFin, ih (by omega)]
        rcases hσ m (by omega) with h1 | h1 <;> rw [h1] <;> omega
    exact haux L (Nat.le_refl L)
  · intro heq j hj
    have hupper_all : ∀ m, m ≤ L → hypercubeCrossExp σ σ' τ τ' m ≤ 4 * (m : Int) := by
      intro m hm
      induction m with
      | zero => simp [hypercubeCrossExp, sumFin]
      | succ m ih =>
        have h1 := ih (by omega)
        have ⟨_, h2⟩ := hterm_bounds m (by omega)
        unfold hypercubeCrossExp at *; simp only [sumFin]; omega
    have hmust4 : (σ j - σ' j) * (τ j - τ' j) = 4 := by
      by_cases h4 : (σ j - σ' j) * (τ j - τ' j) = 4
      · exact h4
      · have ⟨_, hle4⟩ := hterm_bounds j hj
        have hlt4 : (σ j - σ' j) * (τ j - τ' j) < 4 := by omega
        have hlt_sum := sumFin_lt_sumFin (fun i => (σ i - σ' i) * (τ i - τ' i)) (fun _ => (4 : Int)) L j hj
          (fun i hi => (hterm_bounds i hi).2) hlt4
        have hconst4 : ∀ m, sumFin (fun _ => (4 : Int)) m = 4 * (m : Int) := by
          intro m; induction m with | zero => simp [sumFin] | succ m ih => simp only [sumFin, ih]; omega
        rw [hconst4 L] at hlt_sum
        unfold hypercubeCrossExp at heq
        omega
    exact hterm_rigid j hj hmust4
