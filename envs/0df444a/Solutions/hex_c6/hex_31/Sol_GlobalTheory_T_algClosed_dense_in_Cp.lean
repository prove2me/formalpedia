-- Prove2me | solution 1 for GlobalTheory.T.algClosed_dense_in_Cp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:48:21.603398+00:00
-- url     : https://prove2.me/submissions/2fcb1f2e-ff99-47ed-9e03-e5657881eddf

import Mathlib
import Definitions.hex_7c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgClosedDenseInCp
import Mathlib
import Definitions.hex_87.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgClosedDenseInCpStatement
import Theorems.hex_cd.hex_8d.Thm_GlobalTheory_denseRange_of_isAlgClosed_padicComplex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [IsAlgClosed E] (ι : E →+* ℂ_[p]), DenseRange ι := by
  first | exact @GlobalTheory.denseRange_of_isAlgClosed_padicComplex | exact GlobalTheory.denseRange_of_isAlgClosed_padicComplex | (intros; apply GlobalTheory.denseRange_of_isAlgClosed_padicComplex <;> assumption)
end _root_.GlobalTheory.T
