-- Prove2me | Theorems.hex_47.hex_c3.Thm_UpperTheory_V_Cm_lieEq_lie
-- name    : UpperTheory.V.Cm.lieEq_lie
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:19:18.226878+00:00
-- url     : https://prove2.me/theorems/47c3caf8-214f-53a5-8bce-e752bedfba60
-- title:
--   Cm: lie Eq lie
-- statement:
--   The Cm construction uses the lie Eq lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ArchimedeanCompact/InfEmbGrpEq.lean#L56-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ArchimedeanCompact/InfEmbGrpEq.lean#L56-L61

import Definitions.hex_f2.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_InfEmbGrpEq
import Definitions.hex_a9.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_InfEmbGrpEq
import Theorems.hex_59.hex_60.Thm_UpperTheory_V_Fb_lieEq_lie

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open UpperTheory UpperTheory.V UpperTheory.V.Cm
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
variable {E a}

theorem UpperTheory.V.Cm.lieEq_lie (X Y : Matrix (Fin a) (Fin a) (Cinf E)) :
    lieEq E a (toL (X * Y - Y * X)) = ⁅lieEq E a (toL X), lieEq E a (toL Y)⁆ := by sorry
