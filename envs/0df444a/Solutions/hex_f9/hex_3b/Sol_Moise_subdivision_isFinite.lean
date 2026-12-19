-- Prove2me | solution 1 for Moise.subdivision_isFinite
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T14:56:02.0577+00:00
-- url     : https://prove2.me/submissions/64a71f62-79b2-49d2-b69c-8aed722471ff

import Mathlib
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra
import Definitions.hex_2e.hex_d8.Def_Moise_Surfaces
set_option autoImplicit false
open Moise

namespace Moise
theorem main {n : ℕ} (K' K : EuclideanComplex n) (hK : K.IsFinite)
    (h : K'.IsSubdivision K) : K'.IsFinite := by
  have hc : IsCompact K.polyhedron := by
    unfold EuclideanComplex.polyhedron
    refine hK.isCompact_biUnion ?_
    intro σ _
    exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) σ.vertices.finite_toSet
  have hfin := K'.locallyFinite.finite_nonempty_inter_compact hc
  have hsub : K'.simplices ⊆ Subtype.val '' {i : K'.simplices | (i.1.carrier ∩ K.polyhedron).Nonempty} := by
    intro σ hσ
    refine ⟨⟨σ, hσ⟩, ?_, rfl⟩
    obtain ⟨v, hv⟩ := σ.nonempty
    have hvc : v ∈ σ.carrier := subset_convexHull ℝ _ hv
    refine ⟨v, hvc, ?_⟩
    rw [← h.1]
    exact Set.mem_biUnion hσ hvc
  exact (hfin.image Subtype.val).subset hsub
end Moise

theorem solution {n : ℕ} (K' K : EuclideanComplex n) (hK : K.IsFinite)
    (h : K'.IsSubdivision K) : K'.IsFinite := Moise.main K' K hK h
