-- Prove2me | solution 1 for BootRobust.Perf.dom_subset_Dj
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-02T05:49:41.988157+00:00
-- url     : https://prove2.me/submissions/97d6a071-6cb9-4c5a-98c2-fc82b77d30a6

import Mathlib
import Definitions.hex_28.hex_36.Def_BootRobust_Perf_Setting

open BootRobust BootRobust.Perf

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace P2MHole01_63409f38
universe u_1
theorem solution {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ι] (n k : ℕ)
  (N : ℕ → Finset ι) (w : ι → ℝ) (j : ℕ) (D : ι → ℝ) (s : ℝ) (P : ι → ℝ) (hf : lpFeasible n k N w j D s P) :
  D ∈ stdSimplex ℝ ι := by
  have hs : 0 < s := hf.1
  have hP : ∀ i, 0 ≤ P i := hf.2.1
  have hSD : ∀ i, s * D i = P i := hf.2.2.1
  have hsum : (∑ i, P i) = s := hf.2.2.2.1
  refine ⟨?_, ?_⟩
  · intro i
    have hD : D i = P i / s := by
      field_simp [ne_of_gt hs]
      rw [mul_comm, hSD i]
    rw [hD]
    exact div_nonneg (hP i) (le_of_lt hs)
  · have h1 : (∑ i, s * D i) = s * (∑ i, D i) := by
      rw [← Finset.mul_sum Finset.univ D s]
    have h2 : (∑ i, s * D i) = ∑ i, P i := Finset.sum_congr rfl (fun i _ => hSD i)
    have h3 : s * (∑ i, D i) = s := by
      calc
        s * (∑ i, D i) = ∑ i, s * D i := by rw [← h1]
        _ = ∑ i, P i := by rw [← h2]
        _ = s := hsum
    calc
      (∑ i, D i) = ((∑ i, D i) * s) / s := by field_simp [ne_of_gt hs]
      _ = (s * (∑ i, D i)) / s := by rw [mul_comm]
      _ = s / s := by rw [h3]
      _ = 1 := by rw [div_self (ne_of_gt hs)]
end P2MHole01_63409f38

/-- Feasibility of the linear program (22) at `D` forces `D` to be a probability mass:
`0 ≤ D i` (from `0 ≤ P i`, `P i = s · D i` and `s > 0`) and `∑ i, D i = 1` (from
`∑ i, P i = s` and `P i = s · D i`, hence `s · ∑ i, D i = s`). -/
-- riskiest
lemma lpFeasible_stdSimplex (n k : ℕ) (N : ℕ → Finset ι) (w : ι → ℝ) (j : ℕ) (D : ι → ℝ)
    (s : ℝ) (P : ι → ℝ) (hf : lpFeasible n k N w j D s P) : D ∈ stdSimplex ℝ ι := by
  (first | exact P2MHole01_63409f38.solution n k N w j D s P hf | (apply P2MHole01_63409f38.solution <;> assumption))

namespace P2MHole02_a598781e
universe u_1
theorem solution {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ι] (n k : ℕ)
  (N : ℕ → Finset ι) (w : ι → ℝ) (j : ℕ) (D : ι → ℝ) (s : ℝ) (P : ι → ℝ) (hf : lpFeasible n k N w j D s P) :
  ↑k / ↑n ≤ mass D (N j) := by
  rcases hf with ⟨hs, _, hsd, _, _, hNj, _⟩
  have hdiv (i : ι) : D i = P i / s := by
    calc D i = s * D i / s := by field_simp [hs.ne']
      _ = P i / s := by rw [hsd i]
  have hsum : mass D (N j) = (∑ i ∈ N j, P i) / s := by
    calc
      mass D (N j) = ∑ i ∈ N j, D i := rfl
      _ = ∑ i ∈ N j, (P i / s) := by congr; funext i; rw [hdiv i]
      _ = (∑ i ∈ N j, P i) / s := by rw [Finset.sum_div]
  rw [hsum]
  exact (le_div_iff₀ hs).mpr hNj
end P2MHole02_a598781e

/-- Feasibility of (22) forces the lower mass bound of the domain:
`k/n ≤ ∑_{N^j} D` (from `(k/n)·s ≤ ∑_{N^j} P = s · ∑_{N^j} D` and `s > 0`). -/
lemma lpFeasible_mass_lo (n k : ℕ) (N : ℕ → Finset ι) (w : ι → ℝ) (j : ℕ) (D : ι → ℝ)
    (s : ℝ) (P : ι → ℝ) (hf : lpFeasible n k N w j D s P) : (k : ℝ) / n ≤ mass D (N j) := by
  (first | exact P2MHole02_a598781e.solution n k N w j D s P hf | (apply P2MHole02_a598781e.solution <;> assumption))

namespace P2MHole03_1e93b972
universe u_1
theorem solution {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ι] (n k : ℕ)
  (N : ℕ → Finset ι) (w : ι → ℝ) (j : ℕ) (D : ι → ℝ) (s : ℝ) (P : ι → ℝ) (hf : lpFeasible n k N w j D s P) :
  mass D (N (j - (1 : ℕ))) ≤ (↑k - (1 : ℝ)) / ↑n := by
  have h_pos : 0 < s := hf.1
  have h_sD : ∀ i, s * D i = P i := hf.2.2.1
  have h_last : ∑ i ∈ N (j - 1), P i ≤ ((k : ℝ) - 1) / ↑n * s := hf.2.2.2.2.2.2
  have hD : ∀ i, D i = P i / s := by
    intro i
    rw [eq_div_iff h_pos.ne', mul_comm]
    exact h_sD i
  have h_sum : mass D (N (j - 1)) = (∑ i ∈ N (j - 1), P i) / s := by
    calc mass D (N (j - 1))
        = ∑ i ∈ N (j - 1), D i := rfl
        _ = ∑ i ∈ N (j - 1), P i / s := by simp [hD]
        _ = (∑ i ∈ N (j - 1), P i) / s := by rw [← Finset.sum_div]
  rw [h_sum, div_le_iff₀ h_pos]
  linarith [h_last]
end P2MHole03_1e93b972

/-- Feasibility of (22) forces the upper mass bound of the domain:
`∑_{N^{j-1}} D ≤ (k-1)/n` (from `∑_{N^{j-1}} P = s · ∑_{N^{j-1}} D ≤ ((k-1)/n)·s` and `s > 0`). -/
lemma lpFeasible_mass_hi (n k : ℕ) (N : ℕ → Finset ι) (w : ι → ℝ) (j : ℕ) (D : ι → ℝ)
    (s : ℝ) (P : ι → ℝ) (hf : lpFeasible n k N w j D s P) :
    mass D (N (j - 1)) ≤ ((k : ℝ) - 1) / n := by
  (first | exact P2MHole03_1e93b972.solution n k N w j D s P hf | (apply P2MHole03_1e93b972.solution <;> assumption))

/-- (23), p. 11: every distribution `D` at which the linear program (22) is feasible lies in
`D^j_n`; hence off `D^j_n` the partial estimator is the supremum over the empty set, `⊥`. -/
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (n k : ℕ) (N : ℕ → Finset ι)
    (w ℓ : ι → ℝ) (j : ℕ) (D : ι → ℝ) :
    (∀ (s : ℝ) (P : ι → ℝ), lpFeasible n k N w j D s P → D ∈ Dj n k N j) ∧
      (D ∉ Dj n k N j → partialEst n k N w ℓ j D = ⊥) := by
  refine ⟨fun s P h => by
    simp only [Dj, mass]
    exact ⟨lpFeasible_stdSimplex n k N w j D s P h,
      lpFeasible_mass_hi n k N w j D s P h,
      lpFeasible_mass_lo n k N w j D s P h⟩, ?_⟩
  intro hD
  by_contra hne
  have hset : {p : ℝ × (ι → ℝ) | lpFeasible n k N w j D p.1 p.2} = ∅ := by
    apply Set.subset_eq_empty
    · intro p hp
      have hDj : D ∈ Dj n k N j := by
        simp only [Dj, mass]
        exact ⟨lpFeasible_stdSimplex n k N w j D p.1 p.2 hp,
          lpFeasible_mass_hi n k N w j D p.1 p.2 hp,
          lpFeasible_mass_lo n k N w j D p.1 p.2 hp⟩
      exact hD hDj
    · rfl
  rw [partialEst, hset] at hne
  simp at hne
