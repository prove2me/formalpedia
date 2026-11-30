-- Prove2me | solution 1 for GroundTheory.FunctionField.Divisor.riemann_inequality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:36:05.270291+00:00
-- url     : https://prove2.me/submissions/ecd8e073-8306-44bb-abfb-378fb7a9d180

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
import Definitions.hex_8e.hex_c1.Def_GroundTheory_FunctionField_DivisorDegree
import Definitions.hex_18.hex_9b.Def_GroundTheory_FunctionField_Repartition
import Definitions.hex_fa.hex_5c.Def_GroundTheory_FunctionField_ExistsBoundDegSubFinrankL
import Theorems.hex_b7.hex_38.Thm_GroundTheory_FunctionField_genus_eq_genusInt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.FunctionField
open Module Repartition
variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
open Divisor
open GroundTheory.FunctionField.Divisor
namespace GroundTheory.FunctionField.Divisor
theorem _root_.solution (hk : algebraicClosure k K = ⊥) (D : Divisor k K) :
    deg D + 1 - (genus k K : ℤ) ≤ finrank k (L D) := by
  have := le_genusInt D
  rw [← genus_eq_genusInt hk] at this
  linarith
end GroundTheory.FunctionField.Divisor
