-- Prove2me | solution 1 for MetricTSPSublinear.star_sum_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:23:33.561998+00:00
-- url     : https://prove2.me/submissions/867d49c5-1fbc-4649-90c0-4286f22752b6

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Theorems.hex_d8.hex_b4.Thm_MetricTSPSublinear_mst_le_connected
import Theorems.hex_f4.hex_33.Thm_MetricTSPSublinear_claim_3_3
import Theorems.hex_d2.hex_85.Thm_MetricTSPSublinear_claim_3_2

open MetricTSPSublinear in
theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d) :
    (∀ c : Fin n, DoublingMST.mstWeight d ≤ ∑ v, d c v) ∧
    (n : ℝ) * DoublingMST.mstWeight d ≤ ∑ u, ∑ v, d u v ∧
    (n : ℝ) * MetricTSP.tspOpt d ≤ 2 * ∑ u, ∑ v, d u v := by
  classical
  have hnn : ∀ u v, 0 ≤ d u v := by
    intro u v
    have h := hd.2.2 u v u
    rw [(hd.1 u u).2 rfl, hd.2.1 v u] at h
    linarith
  have hcmk : ∀ u v, DoublingMST.edgeCost d s(u, v) = d u v := by
    intro u v
    show min (d u v) (d v u) = d u v
    rw [hd.2.1 v u, min_self]
  have hc0 : ∀ e, 0 ≤ DoublingMST.edgeCost d e := by
    intro e
    induction e with
    | _ x y => rw [hcmk]; exact hnn x y
  have hstar : ∀ c : Fin n, DoublingMST.mstWeight d ≤ ∑ v, d c v := by
    intro c
    set F : Finset (Sym2 (Fin n)) := Finset.univ.image (fun v => s(c, v)) with hF
    have hmem : ∀ v, s(c, v) ∈ F := fun v => Finset.mem_image_of_mem _ (Finset.mem_univ v)
    have hconn : (DoublingMST.completeGraph n).SpanConnected F := by
      intro u v
      refine ⟨.cons s(c, u) Sym2.eq_swap (.cons s(c, v) rfl (.nil _)), fun e he => ?_⟩
      simp only [CombOpt.SpanningTree.Graph.Walk.edges, List.mem_cons, List.not_mem_nil,
        or_false] at he
      rcases he with h | h <;> rw [h] <;> exact hmem _
    have hle := mst_le_connected d hc0 F hconn
    have hw : DoublingMST.treeWeight d F ≤ ∑ v, d c v := by
      unfold DoublingMST.treeWeight
      refine (Finset.sum_image_le_of_nonneg (fun e _ => hc0 e)).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl (fun v _ => hcmk _ _)
    linarith
  have hsum : (n : ℝ) * DoublingMST.mstWeight d ≤ ∑ u, ∑ v, d u v := by
    have h := Finset.sum_le_sum (fun c (_ : c ∈ (Finset.univ : Finset (Fin n))) => hstar c)
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  refine ⟨hstar, hsum, ?_⟩
  have h1 := (claim_3_3 d hd).2
  have h2 := (claim_3_2 d hd).2
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have : MetricTSP.tspOpt d ≤ 2 * DoublingMST.mstWeight d := by linarith
  nlinarith
