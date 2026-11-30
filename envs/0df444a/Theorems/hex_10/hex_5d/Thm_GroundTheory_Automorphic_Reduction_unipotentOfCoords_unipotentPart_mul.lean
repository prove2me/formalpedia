-- Prove2me | Theorems.hex_10.hex_5d.Thm_GroundTheory_Automorphic_Reduction_unipotentOfCoords_unipotentPart_mul
-- name    : GroundTheory.Automorphic.Reduction.unipotentOfCoords_unipotentPart_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:52:29.842144+00:00
-- url     : https://prove2.me/theorems/105d928d-be43-5aff-b86c-0a132fb33756
-- title:
--   Reduction: unipotent Of Coords unipotent Part mul
-- statement:
--   The Reduction construction uses the unipotent Of Coords unipotent Part mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionLocalVolumeGL.lean#L119-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionLocalVolumeGL.lean#L119-L132

import Mathlib
import Definitions.hex_cf.hex_07.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeTorus
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Definitions.hex_4e.hex_f2.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Measure Set Matrix
open scoped NNReal ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
variable [MeasurableSpace (GL (Fin (m + 1)) 𝕜)] [BorelSpace (GL (Fin (m + 1)) 𝕜)]
variable {n : ℕ}

theorem GroundTheory.Automorphic.Reduction.unipotentOfCoords_unipotentPart_mul {b : GL (Fin n) 𝕜}
    (hb : (b : Matrix (Fin n) (Fin n) 𝕜).IsUpperTriangular) :
    ((unipotentOfCoords (unipotentPart (b : Matrix (Fin n) (Fin n) 𝕜)) : GL (Fin n) 𝕜) :
      Matrix (Fin n) (Fin n) 𝕜) * diagonal (fun i => (b : Matrix (Fin n) (Fin n) 𝕜) i i) =
      (b : Matrix (Fin n) (Fin n) 𝕜) := by sorry
