-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IrredMod.starProjection_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:14:34.053151+00:00
-- url     : https://prove2.me/submissions/06c75161-375e-4eb2-a39a-a9a8a598582d

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_36.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalKTypeFiniteStatement
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_17.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleCuspidalFormL2Mem
import Theorems.hex_9c.hex_5e.Thm_GlobalTheory_CompanionTheory_IrredMod_orthogonal_stable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IrredMod
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {K : Type*} [Group K]
namespace GlobalTheory.CompanionTheory.IrredMod
theorem _root_.solution (π : K →* (X →L[ℂ] X)) (hn : ∀ g v, ‖π g v‖ = ‖v‖) {N : Submodule ℂ X}
    [N.HasOrthogonalProjection] (hN : ∀ g, ∀ v ∈ N, π g v ∈ N) (g : K) (v : X) :
    N.starProjection (π g v) = π g (N.starProjection v) := by
  refine Submodule.eq_starProjection_of_mem_orthogonal (hN g _ (Submodule.starProjection_apply_mem _ _)) ?_
  rw [← map_sub]
  exact orthogonal_stable π hn hN g (Submodule.sub_starProjection_mem_orthogonal v)
end GlobalTheory.CompanionTheory.IrredMod
