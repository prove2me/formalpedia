-- Prove2me | solution 2 for Formalism.TwoAdicCyclotomicDecomposition.ModelEmbedding.card_units_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:16.463658+00:00
-- url     : https://prove2.me/submissions/91d5a7c8-866e-4469-a9be-94c0943d5732

import Mathlib
import Definitions.hex_3c.hex_86.Def_Formalism_TameInertiaTowers_StatementGroup
import Definitions.hex_11.hex_d1.Def_Formalism_TameInertiaTowers_CentralOrderTwo_MemDecompositionSubgroupIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Subgroup
open Formalism Formalism.TwoAdicCyclotomicDecomposition
open Formalism.TwoAdicCyclotomicDecomposition.ModelEmbedding
theorem solution : Nat.card ℤˣ = 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
