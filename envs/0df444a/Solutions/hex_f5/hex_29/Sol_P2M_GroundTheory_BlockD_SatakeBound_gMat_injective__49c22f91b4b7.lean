-- Prove2me | solution 1 for P2M_GroundTheory_BlockD_SatakeBound_gMat_injective__49c22f91b4b7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:47:47.699868+00:00
-- url     : https://prove2.me/submissions/1ea574aa-6e67-484e-a335-d2d936b553ca

import Mathlib
import Definitions.hex_b0.hex_17.Def_Formalism_UnipotentAdelicQuotients_ThmBInSatake
import Definitions.hex_dc.hex_5b.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundGroup
import Definitions.hex_9f.hex_43.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundReps
import Theorems.hex_b0.hex_7f.Thm_GroundTheory_Automorphic_Spherical_gMat_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.BlockD
open GroundTheory.BlockD.SatakeBound
open HeckeCharacterZeroLocus.ThmBIn
open GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GLnLocal Iwasawa Finset Matrix
open scoped ValuativeRel
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.BlockD.SatakeBound
theorem _root_.solution (S : Finset (Fin n)) : Function.Injective (gMat (F := F) S) :=
  fun _ _ h => gMat_injective S (congrArg QuotientGroup.mk h)
end GroundTheory.BlockD.SatakeBound
