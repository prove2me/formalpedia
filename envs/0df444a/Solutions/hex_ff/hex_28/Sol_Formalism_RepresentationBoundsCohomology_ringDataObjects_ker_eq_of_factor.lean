-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.ringDataObjects.ker_eq_of_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:23:49.024021+00:00
-- url     : https://prove2.me/submissions/9840a671-115b-4f22-9291-d47e59a7f65d

import Definitions.hex_d2.hex_fb.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_LemmaFiveThreeAnyResidueField
import Definitions.hex_9a.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthKerOfDetEqZero
import Definitions.hex_89.hex_d7.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_KerEqOfFactor
import Theorems.hex_e1.hex_e4.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_relMap_mul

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
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities
namespace Formalism.RepresentationBoundsCohomology.ringDataObjects
theorem _root_.solution {O M : Type*} [CommRing O] [AddCommGroup M] [Module O M] {m n : Type*}
    [Fintype m] [Fintype n] (A : Matrix m n O) (B : Matrix n n O) (C : Matrix m n O)
    (C' : Matrix n m O) (h1 : A = C * B) (h2 : B = C' * A) :
    LinearMap.ker (relMap O M A) = LinearMap.ker (relMap O M B) := by
  ext v
  simp only [LinearMap.mem_ker]
  constructor
  · intro hv
    rw [h2, relMap_mul, hv, map_zero]
  · intro hv
    rw [h1, relMap_mul, hv, map_zero]
end Formalism.RepresentationBoundsCohomology.ringDataObjects
