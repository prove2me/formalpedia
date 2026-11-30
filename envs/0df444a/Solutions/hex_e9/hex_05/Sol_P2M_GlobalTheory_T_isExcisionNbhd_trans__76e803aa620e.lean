-- Prove2me | solution 1 for P2M_GlobalTheory_T_isExcisionNbhd_trans__76e803aa620e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:32:54.77435+00:00
-- url     : https://prove2.me/submissions/7679cf33-c194-4185-a4ad-c0879c2e21ef

import Mathlib
import Definitions.hex_cb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdTrans
import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_36.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdTransStatement
import Theorems.hex_cc.hex_45.Thm_GlobalTheory_EtC_isExcisionNbhd_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A A' A'' : Type) [CommRing A] [CommRing A'] [CommRing A''] [Algebra A A'] [Algebra A' A''] [Algebra A A''] [IsScalarTower A A' A''] (h : A), IsExcisionNbhd A A' h → IsExcisionNbhd A' A'' (algebraMap A A' h) → IsExcisionNbhd A A'' h := by
  first | (exact @GlobalTheory.EtC.isExcisionNbhd_trans) | (exact GlobalTheory.EtC.isExcisionNbhd_trans) | (intros; apply GlobalTheory.EtC.isExcisionNbhd_trans  <;> assumption)
end _root_.GlobalTheory.T
