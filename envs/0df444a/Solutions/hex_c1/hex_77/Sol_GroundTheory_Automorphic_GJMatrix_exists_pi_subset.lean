-- Prove2me | solution 1 for GroundTheory.Automorphic.GJMatrix.exists_pi_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:23:58.355793+00:00
-- url     : https://prove2.me/submissions/fbf6f848-282c-4704-aa6e-dbb5d744e63c

import Mathlib
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open GroundTheory.Global NumberField IsDedekindDomain MeasureTheory Measure Filter Topology
open scoped NumberField.AdeleRing nonZeroDivisors Pointwise
noncomputable section
variable {X : Type*} [AddCommGroup X]
variable [TopologicalSpace X] [IsTopologicalAddGroup X] {𝓗 : Set (AddSubgroup X)}
omit [IsTopologicalAddGroup X]
namespace GroundTheory.Automorphic.GJMatrix
theorem _root_.solution {ι : Type*} [Finite ι]
    (hbasis : ∀ W ∈ 𝓝 (0 : X), ∃ H ∈ 𝓗, (H : Set X) ⊆ W) {W : Set (ι → X)} (hW : W ∈ 𝓝 0) :
    ∃ H ∈ 𝓗, (AddSubgroup.pi Set.univ (fun _ : ι ↦ H) : Set (ι → X)) ⊆ W := by
  rw [nhds_pi, Filter.mem_pi] at hW
  obtain ⟨J, -, t, ht, hJt⟩ := hW
  have hU : (⋂ i, t i) ∈ 𝓝 (0 : X) := Filter.iInter_mem.mpr fun i ↦ ht i
  obtain ⟨H, hH𝓗, hH⟩ := hbasis _ hU
  refine ⟨H, hH𝓗, fun x hx ↦ hJt fun i _ ↦ ?_⟩
  exact Set.mem_iInter.mp (hH (((AddSubgroup.mem_pi _).mp hx) i (Set.mem_univ i))) i
end GroundTheory.Automorphic.GJMatrix
