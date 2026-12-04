-- Prove2me | solution 1 for GroundTheory.Global.continuedDedekindZeta_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:41:29.245726+00:00
-- url     : https://prove2.me/submissions/8efb9186-281a-4a29-baa2-eb6f3b17731b

import Mathlib
import Definitions.hex_a8.hex_26.Def_GroundTheory_GlobalFields_TateThesis_DedekindContinuation
import Definitions.hex_ca.hex_a0.Def_GroundTheory_GlobalFields_TateThesis_DedekindZetaContinuation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped Real
open GroundTheory GroundTheory.Global
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
open HeckeCharacter
namespace GroundTheory.Global
theorem _root_.solution {s : ℂ} (hs : s ≠ 0) :
    continuedDedekindZeta K s = normalizedDedekindZeta K s :=
  Function.update_of_ne hs _ _
end GroundTheory.Global
