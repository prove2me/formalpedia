-- Prove2me | Theorems.hex_3d.hex_55.Thm_GlobalTheory_KummerDiv_exists_split
-- name    : GlobalTheory.KummerDiv.exists_split
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T23:51:26.718052+00:00
-- url     : https://prove2.me/theorems/3d55a6da-ac42-5dd0-a6f7-2c7ec54ff162
-- title:
--   Kummer Div: exists split
-- statement:
--   The Kummer Div construction uses the exists split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothAffineCurveDivisorUnitDecomposition.lean#L29-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothAffineCurveDivisorUnitDecomposition.lean#L29-L61

import Mathlib
import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_fe.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassGroupDedekindAlgClosedDivisibleStatement
import Definitions.hex_38.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SteinitzPiIdealsLinearEquivOfClassGroupProd
import Definitions.hex_18.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothAffineCurveDivisorUnitDecomposition
import Theorems.hex_4e.hex_15.Thm_GlobalTheory_ProjModFinIso_exists_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped nonZeroDivisors
open GlobalTheory.EtC
open GlobalTheory GlobalTheory.KummerDiv
variable {B : Type} [CommRing B] [IsDedekindDomain B]

theorem GlobalTheory.KummerDiv.exists_split (f b : B) (hb : b ≠ 0) :
    ∃ (N : ℕ) (Q : Ideal B), Ideal.span {b} = (Ideal.span {b} ⊔ Ideal.span {f ^ N}) * Q ∧
      Q ⊔ Ideal.span {f} = ⊤ := by sorry
