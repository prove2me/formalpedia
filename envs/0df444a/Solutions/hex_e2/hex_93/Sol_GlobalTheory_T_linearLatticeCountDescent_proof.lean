-- Prove2me | solution 1 for GlobalTheory.T.linearLatticeCountDescent_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:27:35.880973+00:00
-- url     : https://prove2.me/submissions/f4378700-4dd9-4d27-8826-0ff67eb39e4b

import Mathlib
import Definitions.hex_50.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearLatticeCountDescentProof
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_b3.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearLatticeCountDescentProofStatement
import Theorems.hex_80.hex_bf.Thm_GlobalTheory_UnitLemma_Desc_linearDescent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : LinearDescent := by
  first | exact @GlobalTheory.UnitLemma.Desc.linearDescent | exact GlobalTheory.UnitLemma.Desc.linearDescent | (intros; apply GlobalTheory.UnitLemma.Desc.linearDescent <;> assumption)
end _root_.GlobalTheory.T
