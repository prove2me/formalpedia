-- Prove2me | solution 1 for ScreeningFrontiers.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:59:34.354131+00:00
-- url     : https://prove2.me/submissions/26d3c239-8fd7-4221-89ac-c20e2cc2bcf0

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Theorems.hex_0b.hex_7d.Thm_ScreeningFrontiers_core_det
import Theorems.hex_46.hex_da.Thm_ScreeningFrontiers_adj_lotteries_total
import Theorems.hex_29.hex_53.Thm_ScreeningFrontiers_se_frontier_facts
import Theorems.hex_92.hex_88.Thm_ScreeningFrontiers_se_frontier_cover
import Theorems.hex_5d.hex_34.Thm_ScreeningFrontiers_density_type_dist

open MeasureTheory Set ScreeningFrontiers

lemma sf1_Ioo_dense (tl th : ℝ) (htl : tl < th) :
    ∀ t ∈ Icc tl th, ∀ ε > 0, ∃ s ∈ Ioo tl th, |s - t| < ε := by
  intro t ht ε hε
  obtain ⟨κ, hκ0, hκ1, hκε⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ κ * (th - tl) < ε := by
    refine ⟨min 1 (ε / (2 * (th - tl))), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    calc min 1 (ε / (2 * (th - tl))) * (th - tl) ≤ ε / (2 * (th - tl)) * (th - tl) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
      _ = ε / 2 := by have : th - tl ≠ 0 := by linarith
                      field_simp
      _ < ε := by linarith
  refine ⟨(1 - κ) * t + κ * ((tl + th) / 2), ⟨?_, ?_⟩, ?_⟩
  · nlinarith [ht.1, ht.2]
  · nlinarith [ht.1, ht.2]
  · have : (1 - κ) * t + κ * ((tl + th) / 2) - t = κ * ((tl + th) / 2 - t) := by ring
    rw [this, abs_mul, abs_of_pos hκ0]
    have h2 : |(tl + th) / 2 - t| ≤ th - tl := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    calc κ * |(tl + th) / 2 - t| ≤ κ * (th - tl) := mul_le_mul_of_nonneg_left h2 hκ0.le
      _ < ε := hκε

lemma sf1_vmono {X : Type*} [TopologicalSpace X] (tl th : ℝ) (o : X) (v vt : X → ℝ → ℝ)
    (hM : IsScreeningModel tl th o v vt) : ∀ x, MonotoneOn (v x) (Icc tl th) := by
  intro x
  by_cases hx : x = o
  · subst hx; intro a _ b _ _; simp [hM.2.2.1]
  · exact (hM.2.2.2.2.2.2 x hx).monotoneOn

theorem solution {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (tl th : ℝ) (o : X) (v vt : X → ℝ → ℝ) (hM : IsScreeningModel tl th o v vt)
    (Xs : Set X) (hXs : IsSEFrontier v vt o tl th Xs)
    (f : ℝ → ℝ) (hf : IsAdmissibleDensity tl th f)
    (lam : ℝ → ℝ) (hlam : IsRedistributive (Icc tl th) (densityMeasure tl th f) lam) :
    OptimalMenu v (Icc tl th) univ (densityMeasure tl th f) lam (insert o Xs) := by
  obtain ⟨hcpt, htot, hsid⟩ := se_frontier_facts tl th o v vt hM Xs hXs
  obtain ⟨hlot, hAtot⟩ := adj_lotteries_total (surplusLE v tl th) (insert o Xs) htot
  obtain ⟨hμ, hμ0⟩ := density_type_dist tl th f hf
  exact core_det tl th hM.1 v hM.2.2.2.1 (sf1_vmono tl th o v vt hM) (insert o Xs) hcpt
    ⟨o, mem_insert _ _⟩ (surplusLE v tl th) htot hsid _ hlot hAtot (Ioo tl th)
    Ioo_subset_Icc_self (sf1_Ioo_dense tl th hM.1)
    (fun x t ht => se_frontier_cover tl th o v vt hM Xs hXs x t ht) _ hμ hμ0 lam hlam
