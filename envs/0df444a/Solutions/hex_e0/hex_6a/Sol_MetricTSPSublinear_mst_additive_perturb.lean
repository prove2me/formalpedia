-- Prove2me | solution 1 for MetricTSPSublinear.mst_additive_perturb
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:24:16.888703+00:00
-- url     : https://prove2.me/submissions/d10b31c9-9fda-411a-b82e-84d25d232ffe

import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Theorems.hex_3b.hex_3e.Thm_CombOpt_SpanningTree_isSpanningTree_iff_card

theorem solution {n : ℕ} (hn : 1 ≤ n) (d d' : Fin n → Fin n → ℝ) (hd0 : ∀ u v, 0 ≤ d u v)
    (hd0' : ∀ u v, 0 ≤ d' u v) (ε : ℝ) (hε : ∀ u v, |d u v - d' u v| ≤ ε) :
    |DoublingMST.mstWeight d - DoublingMST.mstWeight d'| ≤ ((n : ℝ) - 1) * ε := by
  classical
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε ⟨0, by omega⟩ ⟨0, by omega⟩)
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hcard : ∀ T : Finset (Sym2 (Fin n)), (DoublingMST.completeGraph n).IsSpanningTree T →
      (T.card : ℝ) = (n : ℝ) - 1 := by
    intro T hT
    have h := (CombOpt.SpanningTree.isSpanningTree_iff_card _ T hT.1).mp hT
    rw [Fintype.card_fin] at h
    have := congrArg (Int.cast : ℤ → ℝ) h
    push_cast at this
    exact this
  have hec0 : ∀ e : Fin n → Fin n → ℝ, (∀ u v, 0 ≤ e u v) → ∀ x, 0 ≤ DoublingMST.edgeCost e x := by
    intro e he x
    induction x with
    | _ a b => exact le_min (he a b) (he b a)
  have hbdd : ∀ e : Fin n → Fin n → ℝ, (∀ u v, 0 ≤ e u v) →
      BddBelow {w : ℝ | ∃ T : Finset (Sym2 (Fin n)), (DoublingMST.completeGraph n).IsSpanningTree T ∧
        DoublingMST.treeWeight e T = w} := by
    intro e he
    refine ⟨0, ?_⟩
    rintro w ⟨T, _, rfl⟩
    exact Finset.sum_nonneg (fun x _ => hec0 e he x)
  have one_side : ∀ e e' : Fin n → Fin n → ℝ, (∀ u v, 0 ≤ e u v) → (∀ u v, e u v ≤ e' u v + ε) →
      DoublingMST.mstWeight e ≤ DoublingMST.mstWeight e' + ((n : ℝ) - 1) * ε := by
    intro e e' he hle
    have hec : ∀ x, DoublingMST.edgeCost e x ≤ DoublingMST.edgeCost e' x + ε := by
      intro x
      induction x with
      | _ a b =>
        show min (e a b) (e b a) ≤ min (e' a b) (e' b a) + ε
        rw [← min_add_add_right]
        exact min_le_min (hle a b) (hle b a)
    by_cases hex : ∃ T : Finset (Sym2 (Fin n)), (DoublingMST.completeGraph n).IsSpanningTree T
    · obtain ⟨T0, hT0⟩ := hex
      rw [← sub_le_iff_le_add]
      conv_rhs => unfold DoublingMST.mstWeight
      refine le_csInf ⟨_, T0, hT0, rfl⟩ ?_
      rintro w ⟨T, hT, rfl⟩
      rw [sub_le_iff_le_add]
      have h1 : DoublingMST.mstWeight e ≤ DoublingMST.treeWeight e T := csInf_le (hbdd e he) ⟨T, hT, rfl⟩
      have h2 : DoublingMST.treeWeight e T ≤ DoublingMST.treeWeight e' T + T.card * ε := by
        unfold DoublingMST.treeWeight
        calc ∑ x ∈ T, DoublingMST.edgeCost e x ≤ ∑ x ∈ T, (DoublingMST.edgeCost e' x + ε) :=
              Finset.sum_le_sum (fun x _ => hec x)
          _ = ∑ x ∈ T, DoublingMST.edgeCost e' x + T.card * ε := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [hcard T hT] at h2
      linarith
    · push Not at hex
      have hempty : ∀ f : Fin n → Fin n → ℝ,
          {w : ℝ | ∃ T : Finset (Sym2 (Fin n)), (DoublingMST.completeGraph n).IsSpanningTree T ∧
            DoublingMST.treeWeight f T = w} = ∅ := by
        intro f
        ext w
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨T, hT, _⟩
        exact hex T hT
      unfold DoublingMST.mstWeight
      rw [hempty e, hempty e', Real.sInf_empty]
      nlinarith
  have a := one_side d d' hd0 (fun u v => by have := (abs_le.mp (hε u v)).2; linarith)
  have b := one_side d' d hd0' (fun u v => by have := (abs_le.mp (hε u v)).1; linarith)
  rw [abs_le]; constructor <;> linarith
