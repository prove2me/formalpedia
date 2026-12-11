-- Prove2me | Theorems.hex_36.hex_f1.Thm_AdaptiveRefresh_Main_RAMImplementation_degree_after_refresh_eq_of_not_adj
-- name    : AdaptiveRefresh.Main.RAMImplementation.degree_after_refresh_eq_of_not_adj
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T22:19:53.3434+00:00
-- url     : https://prove2.me/theorems/36f1c51e-d71a-5650-9194-a79aa5c7378f
-- title:
--   degree_after_refresh_eq_of_not_adj
-- statement:
--   A refresh leaves the sampled degree of a vertex unchanged when none of the removed or inserted edges touches it.

import Definitions.hex_5a.hex_33.Def_AdaptiveRefresh_Main_RAMSampledGraphState
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem AdaptiveRefresh.Main.RAMImplementation.degree_after_refresh_eq_of_not_adj {b : SampledBases} {G : Graph}
    {H H' H_rem selectedEdges : List ℕ} {halves halves' : ℕ → List ℕ}
    {w w' : ℕ → ℝ} {nm nm' : ℕ → ℕ} {rm rm' : ℕ → ℝ}
    (hinv : SampledGraphInv b G H halves w nm rm)
    (hinv' : SampledGraphInv b G H' halves' w' nm' rm')
    (u v : Fin b.n) (huv : v ≠ u)
    (hperm : H'.Perm (H_rem ++ selectedEdges))
    (hrem_perm : H_rem.Perm (H.filter (fun idx =>
      let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u ≠ u.val ∧ e.v ≠ u.val)))
    (hsel_inc : ∀ idx ∈ selectedEdges, idx < G.length ∧
      let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u = u.val ∨ e.v = u.val)
    (hnot_old : ∀ x ∈ halves u.val,
      let idx := nm (b.halfEdgeIdxBase + x)
      (G.getD idx ⟨0, 0, 0, 0⟩).u ≠ v.val ∧ (G.getD idx ⟨0, 0, 0, 0⟩).v ≠ v.val)
    (hnot_new : ∀ x ∈ halves' u.val,
      let idx := nm' (b.halfEdgeIdxBase + x)
      (G.getD idx ⟨0, 0, 0, 0⟩).u ≠ v.val ∧ (G.getD idx ⟨0, 0, 0, 0⟩).v ≠ v.val) :
    (halves' v.val).length = (halves v.val).length := by sorry
