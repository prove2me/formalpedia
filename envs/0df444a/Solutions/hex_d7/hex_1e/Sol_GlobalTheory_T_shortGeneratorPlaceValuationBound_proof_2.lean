-- Prove2me | solution 2 for GlobalTheory.T.shortGeneratorPlaceValuationBound_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:24:28.044166+00:00
-- url     : https://prove2.me/submissions/40e2c5a3-5503-42ba-b3a5-574e5ed8c960

import Mathlib
import Definitions.hex_af.hex_56.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ShortGeneratorPlaceValuationBoundProof
import Definitions.hex_dd.hex_a6.Def_Development_AbelianVarietyTheory_Statements_ShortVectorBound_ScaledLatticesInSupLattices
import Definitions.hex_09.hex_41.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ShortGeneratorPlaceValuationBoundProofStatement
import Theorems.hex_c0.hex_39.Thm_GlobalTheory_ShortBound_shortBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.L2.Pj GlobalTheory.PtTie GlobalTheory.PlaceTop
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ShortBoundSt := by
  first | exact @GlobalTheory.ShortBound.shortBound | exact GlobalTheory.ShortBound.shortBound | (intros; apply GlobalTheory.ShortBound.shortBound <;> assumption)
end _root_.GlobalTheory.T
