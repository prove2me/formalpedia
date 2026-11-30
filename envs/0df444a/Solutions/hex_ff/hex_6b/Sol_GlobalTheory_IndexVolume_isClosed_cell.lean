-- Prove2me | solution 1 for GlobalTheory.IndexVolume.isClosed_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:27:50.550842+00:00
-- url     : https://prove2.me/submissions/d5d7a01e-aa7f-4fa5-92a5-8d6027a1fa71

import Mathlib
import Definitions.hex_bf.hex_0b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_GLVolumeIndex
import Definitions.hex_bb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableSetPreSingleton
import Theorems.hex_ba.hex_0e.Thm_GlobalTheory_IndexVolume_cell_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndexVolume
open MeasureTheory Matrix Finset ValuativeRel
open Formalism.MainNotions.ZetaProductPairs (qE zetaProd idxPar Lpair)
open GlobalTheory.IndefiniteRowSideFullHecke.GLVolumeIndex
open scoped Classical
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.IndexVolume
theorem _root_.solution (c : 𝓀[F]) : IsClosed (cell c) := by
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective c
  rw [cell_eq]
  refine IsClosed.preimage (by fun_prop) ?_
  have : cell (0 : 𝓀[F]) = Subtype.val '' (𝓂[F] : Set 𝒪[F]) := by
    ext x
    constructor
    · rintro ⟨z, rfl, hz⟩
      exact ⟨z, (IsLocalRing.residue_eq_zero_iff _).1 hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, rfl, (IsLocalRing.residue_eq_zero_iff _).2 hz⟩
  rw [this]
  have : T2Space F := by
    letI := IsTopologicalAddGroup.rightUniformSpace F
    haveI := isUniformAddGroup_of_addCommGroup (G := F)
    infer_instance
  exact ((IsNoetherianRing.isClosed_ideal 𝓂[F]).isCompact.image continuous_subtype_val).isClosed
end GlobalTheory.IndexVolume
