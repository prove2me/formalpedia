-- Prove2me | solution 1 for GroundTheory.PAdicHodge.map_logPoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:00:19.611946+00:00
-- url     : https://prove2.me/submissions/eb0a345b-5ddf-430d-92b0-c6f169ca35a8

import Mathlib
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open Ideal WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {R : Type*} [CommRing R]
namespace GroundTheory.PAdicHodge
theorem _root_.solution {S : Type*} [CommRing S] (f : R →+* S) (k : ℕ) (z : R) :
    f (logPoly k z) = logPoly k (f z) := by
  simp [logPoly, map_sum, map_mul, map_intCast, map_pow]
end GroundTheory.PAdicHodge
