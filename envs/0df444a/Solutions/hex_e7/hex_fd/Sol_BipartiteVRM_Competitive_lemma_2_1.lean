-- Prove2me | solution 1 for BipartiteVRM.Competitive.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:56:37.631453+00:00
-- url     : https://prove2.me/submissions/f96c7f41-84b2-4eb8-8d6f-bd45412276ad

import Definitions.hex_9e.hex_c2.Def_BipartiteVRM_Competitive_Specifications

set_option autoImplicit false

open BipartiteVRM.Competitive

namespace OFFaux

theorem edge_nonneg {X : Type*} [MetricSpace X] (I : Input X) (e : Edge) :
    0 ≤ edgeDistance I e := by
  unfold edgeDistance taDistance; positivity

theorem md_nonneg {X : Type*} [MetricSpace X] (I : Input X) (M : Matching) :
    0 ≤ matchingDistance I M :=
  Finset.sum_nonneg (fun e _ => edge_nonneg I e)

theorem cost_ge {X : Type*} [MetricSpace X] (I : Input X) (M : Matching) (τ : Edge → ℝ)
    (h : FeasibleTimes I M τ) : matchingDistance I M ≤ totalCost I M τ := by
  unfold matchingDistance totalCost
  apply Finset.sum_le_sum
  intro e he
  have hτ := h e he
  unfold edgeDistance taDistance
  have h1 := le_trans (le_max_left _ _) hτ
  have h2 := le_trans (le_max_right _ _) hτ
  have : |I.arrival (Sum.inl e.1) - I.arrival (Sum.inr e.2)| ≤
      (τ e - I.arrival (Sum.inl e.1)) + (τ e - I.arrival (Sum.inr e.2)) := by
    rw [abs_le]; constructor <;> linarith
  linarith

noncomputable def tmax {X : Type*} (I : Input X) : Edge → ℝ :=
  fun e => max (I.arrival (.inl e.1)) (I.arrival (.inr e.2))

theorem tmax_feasible {X : Type*} (I : Input X) (M : Matching) :
    FeasibleTimes I M (tmax I) := fun _ _ => le_refl _

theorem cost_tmax {X : Type*} [MetricSpace X] (I : Input X) (M : Matching) :
    totalCost I M (tmax I) = matchingDistance I M := by
  unfold totalCost matchingDistance tmax edgeDistance taDistance
  apply Finset.sum_congr rfl
  intro e _
  rcases le_total (I.arrival (.inl e.1)) (I.arrival (.inr e.2)) with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring

theorem offlineInf_eq {X : Type*} [MetricSpace X] (I : Input X) (M : Matching)
    (hM : IsOptimal I M) : offlineInf I = ENNReal.ofReal (matchingDistance I M) := by
  apply le_antisymm
  · unfold offlineInf
    refine iInf_le_of_le M (iInf_le_of_le hM.1 (iInf_le_of_le (tmax I)
      (iInf_le_of_le (tmax_feasible I M) ?_)))
    rw [cost_tmax]
  · unfold offlineInf
    refine le_iInf fun N => le_iInf fun hN => le_iInf fun σ => le_iInf fun hσ => ?_
    exact ENNReal.ofReal_le_ofReal (le_trans (hM.2 N hN) (cost_ge I N σ hσ))

theorem OPT_eq {X : Type*} [MetricSpace X] (I : Input X) (M : Matching)
    (hM : IsOptimal I M) : OPT I = matchingDistance I M := by
  unfold OPT
  rw [offlineInf_eq I M hM, ENNReal.toReal_ofReal (md_nonneg I M)]

end OFFaux

theorem solution {X : Type*} [MetricSpace X] (I : Input X)
    (Mstar : Matching) (hMstar : IsOptimal I Mstar) :
    OPT I = matchingDistance I Mstar :=
  OFFaux.OPT_eq I Mstar hMstar
