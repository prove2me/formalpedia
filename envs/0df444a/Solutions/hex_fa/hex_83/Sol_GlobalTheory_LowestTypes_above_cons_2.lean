-- Prove2me | solution 2 for GlobalTheory.LowestTypes.above_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:21:34.368052+00:00
-- url     : https://prove2.me/submissions/456355c7-e92a-4689-a6f4-efb201e55899

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_b2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
open GlobalTheory GlobalTheory.LowestTypes
theorem solution (e : ℚ) (l : List ℚ) (v : ℚ) :
    above (e :: l) v = (if v < e then 1 else 0) + above l v := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
