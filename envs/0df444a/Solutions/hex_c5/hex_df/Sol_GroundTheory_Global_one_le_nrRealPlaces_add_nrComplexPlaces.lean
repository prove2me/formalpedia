-- Prove2me | solution 1 for GroundTheory.Global.one_le_nrRealPlaces_add_nrComplexPlaces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:39:22.35453+00:00
-- url     : https://prove2.me/submissions/2ecd2b8b-5ae8-463e-b7e2-50f7fca6288a

import Mathlib
import Definitions.hex_ca.hex_a0.Def_GroundTheory_GlobalFields_TateThesis_DedekindZetaContinuation
import Definitions.hex_56.hex_9c.Def_GroundTheory_GlobalFields_AnalyticClassNumber_ClassNumberFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField InfinitePlace NumberField.Units Complex Topology Filter Set
open scoped Real
open GroundTheory GroundTheory.Global
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution : 1 ≤ nrRealPlaces K + nrComplexPlaces K := by
  rw [← card_eq_nrRealPlaces_add_nrComplexPlaces]
  exact Fintype.card_pos
end GroundTheory.Global
