-- Prove2me | solution 1 for PaperI.packing_le_cover
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:45:08.775707+00:00
-- url     : https://prove2.me/submissions/83a64619-fbf6-43e8-ac9c-71bd8062a0f6

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Theorems.hex_fc.hex_db.Thm_ErdosPaperI_FiniteLP_toE_apply
attribute [local simp] ErdosPaperI.FiniteLP.toE_apply



set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace PaperI
theorem _root_.solution {w : Finset V → ℝ} {y : Sym2 V → ℝ} (hw : IsFracTrianglePacking G w)
    (hy : IsFracTriangleCover G y) : ∑ t ∈ G.cliqueFinset 3, w t ≤ ∑ e, y e := by
  calc ∑ t ∈ G.cliqueFinset 3, w t
      ≤ ∑ t ∈ G.cliqueFinset 3, w t * ∑ e ∈ edgesIn G t, y e :=
        sum_le_sum fun t ht => le_mul_of_one_le_right (hw.1 t) (hy.2 t ht)
    _ = ∑ t ∈ G.cliqueFinset 3, ∑ e ∈ edgesIn G t, w t * y e := by simp only [mul_sum]
    _ = ∑ e ∈ G.edgeFinset, ∑ t ∈ G.cliqueFinset 3 with e ∈ edgesIn G t, w t * y e := by
        refine Finset.sum_comm' fun t e => ?_
        simp only [mem_filter]
        constructor
        · rintro ⟨ht, he⟩
          exact ⟨⟨ht, he⟩, (mem_filter.mp he).1⟩
        · rintro ⟨⟨ht, he⟩, -⟩
          exact ⟨ht, he⟩
    _ = ∑ e ∈ G.edgeFinset, (∑ t ∈ G.cliqueFinset 3 with e ∈ edgesIn G t, w t) * y e := by
        simp only [sum_mul]
    _ ≤ ∑ e ∈ G.edgeFinset, y e :=
        sum_le_sum fun e he => mul_le_of_le_one_left (hy.1 e) (hw.2 e he)
    _ ≤ ∑ e, y e := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => hy.1 e
end PaperI
