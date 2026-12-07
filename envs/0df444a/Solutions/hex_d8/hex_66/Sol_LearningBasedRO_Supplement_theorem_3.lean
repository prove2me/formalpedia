-- Prove2me | solution 1 for LearningBasedRO.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:10:16.287259+00:00
-- url     : https://prove2.me/submissions/8bc32f6c-e6aa-4642-a277-086d0a9bd5db

import Mathlib
import Definitions.hex_84.hex_77.Def_LearningBasedRO_Model
import Definitions.hex_d8.hex_d6.Def_LearningBasedRO_Supplement_Reconstruction

open MeasureTheory

open LearningBasedRO
open LearningBasedRO.Supplement

/-- **Theorem 3 (Feasibility guarantee for reconstruction).** Given any solution `x̂₀`, if `ρ` is the
`(1 - ϵ)`-quantile of `max_{j=1,…,l} (gⱼ(x̂₀; ξ) - bⱼ) / kⱼ`, then any feasible solution of the
reconstructed robust program (9) is also feasible for the chance-constrained program (8),
`P(g(x; ξ) ≤ b) ≥ 1 - ϵ`.
Hong–Huang–Lam, arXiv:1704.04342v2, Theorem 3, p.13.

**Formalization Note** `g(x; ξ) ∈ ℝˡ` is `g x ξ : Fin l → ℝ` with the componentwise order; (8) is
the base `CCPFeasible` with safety set `{y : y ≤ b}`; `k` is a positive vector (`kⱼ > 0`); `ρ` is
`reconQuantile`, the lower `(1 - ϵ)`-quantile. `x̂₀` is arbitrary (not necessarily feasible for (8)).
`ξ ↦ gⱼ(x̂₀; ξ)` is assumed measurable, which the page's `P(g(x̂₀; ξ) ≤ b + ρk)` presupposes;
nothing is assumed about `g(x; ·)` for other `x`. The decision set `X` and the data space `E`
are arbitrary (the page: `ℝᵈ`, `ℝᵐ`); `P` is a probability measure and `0 < ϵ < 1`. -/
theorem solution {X E : Type*} [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P]
    (ϵ : ℝ) (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1) {l : ℕ} (g : X → E → (Fin l → ℝ)) (b k : Fin l → ℝ)
    (hk : ∀ j, 0 < k j) (x₀ : X) (hg : ∀ j, Measurable fun ξ => g x₀ ξ j) (x : X)
    (hx : ReconFeasible P g b k ϵ x₀ x) : CCPFeasible P g (Set.Iic b) ϵ x := by
      set A : ℝ → Set E := fun q => {ξ | ∀ j, (g x₀ ξ j - b j) / k j ≤ q} with hA
      set S : Set ℝ := {q : ℝ | ENNReal.ofReal (1 - ϵ) ≤ P (A q)} with hS
      have hρ : reconQuantile P g b k ϵ x₀ = sInf S := rfl
      have hAmono : Monotone A := by
        intro q q' h ξ hξ j
        exact (hξ j).trans h
      have hAmeas : ∀ q, MeasurableSet (A q) := by
        intro q
        have : A q = ⋂ j, {ξ | (g x₀ ξ j - b j) / k j ≤ q} := by
          ext ξ; simp [hA]
        rw [this]
        exact MeasurableSet.iInter fun j =>
          measurableSet_le (((hg j).sub_const _).div_const _) measurable_const
      have hSup : ∀ q q', q ≤ q' → q ∈ S → q' ∈ S := by
        intro q q' h hq
        exact hq.trans (measure_mono (hAmono h))
      have hSne : S.Nonempty := by
        by_contra hne
        rw [Set.not_nonempty_iff_eq_empty] at hne
        have hlt : ∀ n : ℕ, P (A n) < ENNReal.ofReal (1 - ϵ) := by
          intro n
          by_contra h
          push_neg at h
          have : (n : ℝ) ∈ S := h
          rw [hne] at this
          exact this
        have hU : (⋃ n : ℕ, A n) = Set.univ := by
          apply Set.eq_univ_of_forall
          intro ξ
          obtain ⟨M, hM⟩ := (Set.finite_range fun j => (g x₀ ξ j - b j) / k j).bddAbove
          obtain ⟨n, hn⟩ := exists_nat_ge M
          exact Set.mem_iUnion.2 ⟨n, fun j => (hM ⟨j, rfl⟩).trans hn⟩
        have h1 : P (⋃ n : ℕ, A n) = ⨆ n : ℕ, P (A n) :=
          Monotone.measure_iUnion (fun m n h => hAmono (by exact_mod_cast h))
        rw [hU, measure_univ] at h1
        have h2 : (⨆ n : ℕ, P (A n)) ≤ ENNReal.ofReal (1 - ϵ) := iSup_le fun n => (hlt n).le
        rw [← h1] at h2
        have h3 : ENNReal.ofReal (1 - ϵ) < 1 := by
          rw [← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)
        exact absurd (h2.trans_lt h3) (lt_irrefl _)
      have hmem : sInf S ∈ S := by
        by_cases hbdd : BddBelow S
        · set ρ := sInf S
          have hn : ∀ n : ℕ, ρ + 1 / ((n : ℝ) + 1) ∈ S := by
            intro n
            have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            obtain ⟨q, hq, hqlt⟩ := exists_lt_of_csInf_lt hSne (show sInf S < ρ + 1 / ((n : ℝ) + 1) by linarith)
            exact hSup q _ hqlt.le hq
          have hI : A ρ = ⋂ n : ℕ, A (ρ + 1 / ((n : ℝ) + 1)) := by
            ext ξ
            simp only [Set.mem_iInter, hA, Set.mem_setOf_eq]
            constructor
            · intro h n j
              have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
              linarith [h j]
            · intro h j
              by_contra hc
              push_neg at hc
              obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hc)
              have := h n j
              linarith
          have hanti : Antitone fun n : ℕ => A (ρ + 1 / ((n : ℝ) + 1)) := by
            intro m n hmn
            apply hAmono
            have : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmn
            have := one_div_le_one_div_of_le (by positivity) this
            linarith
          show ENNReal.ofReal (1 - ϵ) ≤ P (A ρ)
          rw [hI, Antitone.measure_iInter hanti (fun n => (hAmeas _).nullMeasurableSet)
            ⟨0, measure_ne_top _ _⟩]
          exact le_iInf fun n => hn n
        · rw [Real.sInf_of_not_bddBelow hbdd]
          rw [not_bddBelow_iff] at hbdd
          obtain ⟨y, hy, hy0⟩ := hbdd 0
          exact hSup y 0 hy0.le hy
      have hsub : A (sInf S) ⊆ {ξ | g x ξ ∈ Set.Iic b} := by
        intro ξ hξ
        apply hx
        show g x₀ ξ ≤ b + reconQuantile P g b k ϵ x₀ • k
        rw [hρ]
        intro j
        have h1 := hξ j
        rw [div_le_iff₀ (hk j)] at h1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      exact hmem.trans (measure_mono hsub)
