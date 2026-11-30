-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.ringDataObjects.bcM_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:35:24.904978+00:00
-- url     : https://prove2.me/submissions/ad94afca-e2b7-41cb-9fd1-54dfca05c8ea

import Definitions.hex_53.hex_e4.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_ChainFromPrimitiveData
import Definitions.hex_ae.hex_66.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_RingObjectsExist
import Definitions.hex_e2.hex_9c.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_DeltaRing
import Definitions.hex_df.hex_b4.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_DensityPointOfCornerSimple
import Definitions.hex_9e.hex_d8.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_Density
import Definitions.hex_5d.hex_1d.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_CornerSimple
import Definitions.hex_eb.hex_8c.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_MemCcIdealIffForall
import Definitions.hex_9a.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthKerOfDetEqZero
import Definitions.hex_6c.hex_5d.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_AbsIrrOfSpan
import Theorems.hex_23.hex_f7.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_mem_bcT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.ringDataObjects
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.RepresentationBoundsCohomology.BR
namespace Formalism.RepresentationBoundsCohomology.ringDataObjects
theorem _root_.solution {O : Type} (O' : Type) [CommRing O] [CommRing O'] [Algebra O O'] {X d G : Type} [Fintype d]
    [DecidableEq d] [Group G] (T : Subalgebra O (X → O)) (r : G →* (X → Matrix d d O))
    {a : X → Matrix d d O} (ha : a ∈ tSpan T r) : bcM O' a ∈ tSpan (bcT O' T) (bcR O' r) := by
  obtain ⟨S, c, hc, rfl⟩ := ha
  refine ⟨S, fun g x => algebraMap O O' (c g x), fun g => mem_bcT O' T (hc g), ?_⟩
  funext x; ext i j
  simp [bcM, bcR, Finset.sum_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun g _ => (Algebra.smul_def _ _).symm
end Formalism.RepresentationBoundsCohomology.ringDataObjects
