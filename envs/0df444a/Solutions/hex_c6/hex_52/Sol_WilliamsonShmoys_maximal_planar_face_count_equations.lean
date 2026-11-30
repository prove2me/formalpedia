-- Prove2me | solution 1 for WilliamsonShmoys.maximal_planar_face_count_equations
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-28T18:16:59.209653+00:00
-- url     : https://prove2.me/submissions/4fe84dd4-ee96-461e-845f-ebc7c209c241

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_2a.hex_a9.Thm_WilliamsonShmoys_maximal_drawable_graph_euler_face_count
import Theorems.hex_bb.hex_1e.Thm_WilliamsonShmoys_maximal_drawable_graph_incidence_for_euler_count

set_option autoImplicit false

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (L : SimpleGraph V)
    (hL : WilliamsonShmoys.HasPlanarDrawingOn L)
    (hMax : ∀ M : SimpleGraph V,
      WilliamsonShmoys.HasPlanarDrawingOn M → L ≤ M → L = M)
    (hCard : 3 ≤ Fintype.card V) :
    ∃ f : ℕ,
      Fintype.card V + f = L.edgeSet.ncard + 2 ∧
      3 * f = 2 * L.edgeSet.ncard := by
  obtain ⟨f, hEuler⟩ :=
    WilliamsonShmoys.maximal_drawable_graph_euler_face_count L hL hMax hCard
  exact ⟨f, hEuler,
    WilliamsonShmoys.maximal_drawable_graph_incidence_for_euler_count
      L hL hMax hCard f hEuler⟩