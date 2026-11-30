-- Prove2me | Theorems.hex_12.hex_91.Thm_GlobalTheory_RowLatAssembly_sub_smul_mem
-- name    : GlobalTheory.RowLatAssembly.sub_smul_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:40:37.984922+00:00
-- url     : https://prove2.me/theorems/12911b67-d852-5dc8-a97b-d7ee120c57c1
-- title:
--   Row Lat Assembly: sub smul mem
-- statement:
--   The Row Lat Assembly construction uses the sub smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeInfIsotropicEqSumFractionalIdealSmul.lean#L78-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeInfIsotropicEqSumFractionalIdealSmul.lean#L78-L86

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_a8.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Ia
import Definitions.hex_80.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeInfIsotropicEqSumFractionalIdealSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open GlobalTheory GlobalTheory.RowLatAssembly
open Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ} {T : E}

theorem GlobalTheory.RowLatAssembly.sub_smul_mem (F : FlagG S r T) (a : Fin r) {y w : S.V} (hy : y ∈ F.Xa (a.val + 1))
    (hw : w ∈ F.Xa (a.val + 1)) (hw1 : F.coefX w a = 1) :
    y - F.coefX y a • w ∈ F.Xa a.val := by sorry
