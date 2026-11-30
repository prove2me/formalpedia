-- Prove2me | solution 1 for CompetitiveChores.RichFamily.corollary_10
-- status  : ACCEPTED   (prove)
-- author  : @Anders Rodem
-- created : 2026-11-29T14:35:15.548276+00:00
-- url     : https://prove2.me/submissions/7ed18620-2bc5-4d83-b127-05ed98363117

import Mathlib
import Definitions.hex_e4.hex_22.Def_CompetitiveChores_RichFamily_Setting
import Definitions.hex_4d.hex_83.Def_CompetitiveChores_RichFamily_Graphs
open CompetitiveChores.RichFamily

variable {n m : ℕ}

/-- Corollary 10 (Pareto indifference), p. 14: if `u` is a competitive utility profile, then any
feasible allocation `z` with `u = u(z)` is competitive. -/
theorem solution (v : Fin n → Fin m → ℝ) (hv : ∀ i j, v i j < 0) (b : Fin n → ℝ)
    (hb : ∀ i, b i < 0) (u : Fin n → ℝ) (hu : IsCompetitiveProfile v b u)
    (z : Fin n → Fin m → ℝ) (hz : IsFeasible z) (hzu : utilityProfile v z = u) :
    IsCompetitive v b z := by
  classical
  rcases hu with ⟨w, ⟨p, hw, hp, hopt⟩, hwu⟩
  have heq (i : Fin n) : bundleUtility v i (z i) = bundleUtility v i (w i) :=
    congrFun (hzu.trans hwu.symm) i
  have lower (i : Fin n) : b i ≤ bundlePrice p (z i) := by
    by_contra! hlow
    have hcost : bundlePrice p (z i) < 0 := hlow.trans (hb i)
    obtain ⟨j, hj⟩ : ∃ j, 0 < z i j := by
      by_contra! hall
      have hzero (j : Fin m) : z i j = 0 := le_antisymm (hall j) (hz.1 i j)
      simp [bundlePrice, hzero] at hcost
    have hu' : bundleUtility v i (z i) < 0 := by
      apply Finset.sum_neg'
      · intro j _; exact mul_nonpos_of_nonpos_of_nonneg (hv i j).le (hz.1 i j)
      · exact ⟨j, Finset.mem_univ _, mul_neg_of_neg_of_pos (hv i j) hj⟩
    let c := b i / bundlePrice p (z i)
    have hc : 0 < c := div_pos_of_neg_of_neg (hb i) hcost
    have hc1 : c < 1 := (div_lt_one_of_neg hcost).2 hlow
    have hscale (q : Fin m → ℝ) : (∑ j, q j * (c * z i j)) = c * ∑ j, q j * z i j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    have hbudget : bundlePrice p (fun j => c * z i j) = b i := by
      rw [bundlePrice, hscale]; exact div_mul_cancel₀ _ hcost.ne
    have hh := (hopt i).2 (fun j => c * z i j) (fun j => mul_nonneg hc.le (hz.1 i j)) hbudget.le
    change (∑ j, v i j * (c * z i j)) ≤ bundleUtility v i (w i) at hh
    rw [hscale, ← heq] at hh
    change c * bundleUtility v i (z i) ≤ bundleUtility v i (z i) at hh
    nlinarith [mul_pos (sub_pos.mpr hc1) (neg_pos.mpr hu')]
  have total (a : Fin n → Fin m → ℝ) (ha : IsFeasible a) : (∑ i, bundlePrice p (a i)) = ∑ j, p j := by
    unfold bundlePrice; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, ha.2, mul_one]
  have each := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun i _ => (hopt i).1.trans (lower i))).1 ((total w hw).trans (total z hz).symm)
  refine ⟨p, hz, hp, fun i => ⟨?_, ?_⟩⟩
  · rw [← each i (Finset.mem_univ _)]; exact (hopt i).1
  · intro x hx hx'; rw [heq]; exact (hopt i).2 x hx hx'
