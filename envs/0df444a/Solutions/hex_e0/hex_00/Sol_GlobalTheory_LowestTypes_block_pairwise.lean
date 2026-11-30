-- Prove2me | solution 1 for GlobalTheory.LowestTypes.block_pairwise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:15:19.358046+00:00
-- url     : https://prove2.me/submissions/757f56bd-11b5-49df-bdd5-7232e5efcd3d

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_b2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockUnitary
import Theorems.hex_dc.hex_e0.Thm_GlobalTheory_LowestTypes_block_eq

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
namespace GlobalTheory.LowestTypes
theorem _root_.solution (t : ℕ) : (block t).Pairwise (· > ·) := by
  rw [block_eq, List.pairwise_map]
  refine List.pairwise_lt_range.imp fun {a b} h => ?_
  have : (a : ℚ) < b := by exact_mod_cast h
  show _ - (b : ℚ) < _ - (a : ℚ)
  linarith
end GlobalTheory.LowestTypes
