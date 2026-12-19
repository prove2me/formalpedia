-- Prove2me | solution 1 for Moise.triangulation_2manifold
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T15:04:18.520967+00:00
-- url     : https://prove2.me/submissions/cbe06c67-66a1-4fe1-a9c7-e8216aab6629
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra
import Theorems.hex_7e.hex_4d.Thm_Moise_manifold2_triangulable_dim_le_two
import Theorems.hex_20.hex_c9.Thm_Moise_complex_dim_le_two_embeds_in_five

set_option autoImplicit false
open Moise

theorem solution (M : Type*) [TopologicalSpace M]
    (hM : IsTopologicalManifoldWithBoundary 2 M) :
    ∃ K : EuclideanComplex 5, Nonempty (K.polyhedron ≃ₜ M) := by
  obtain ⟨m, K, hK, ⟨e⟩⟩ := Moise.manifold2_triangulable_dim_le_two M hM
  obtain ⟨K', ⟨e'⟩⟩ := Moise.complex_dim_le_two_embeds_in_five K hK
  exact ⟨K', ⟨e'.symm.trans e⟩⟩
