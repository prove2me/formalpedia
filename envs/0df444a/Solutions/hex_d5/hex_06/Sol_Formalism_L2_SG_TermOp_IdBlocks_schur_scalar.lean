-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.IdBlocks.schur_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:06:58.841895+00:00
-- url     : https://prove2.me/submissions/6fe04ecb-192e-46b1-a5f2-a9eb61d55c8e

import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
import Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal InnerProductSpace
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.IdBlocks
variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
namespace Formalism.L2.SG.TermOp.IdBlocks
theorem _root_.solution (H : Set G) (π : G → (V →L[ℂ] V)) (hirr : IrrOn H π) (T : V →ₗ[ℂ] V)
    (hT : ∀ h ∈ H, ∀ x, T (π h x) = π h (T x)) : ∃ c : ℂ, ∀ x, T x = c • x := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨0, fun x => Subsingleton.elim _ _⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  refine ⟨c, fun x => ?_⟩
  have hinv : ∀ h ∈ H, ∀ y ∈ Module.End.eigenspace T c, π h y ∈ Module.End.eigenspace T c := by
    intro h hh y hy
    rw [Module.End.mem_eigenspace_iff] at hy ⊢
    rw [hT h hh, hy, map_smul]
  rcases hirr _ hinv with h0 | h1
  · exact absurd h0 (Module.End.hasEigenvalue_iff.1 hc)
  · have : x ∈ Module.End.eigenspace T c := h1 ▸ Submodule.mem_top
    exact Module.End.mem_eigenspace_iff.1 this
end Formalism.L2.SG.TermOp.IdBlocks
