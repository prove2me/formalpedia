-- Prove2me | Theorems.hex_3d.hex_7a.Thm_UpperTheory_V_Cm_coe_grpEq
-- name    : UpperTheory.V.Cm.coe_grpEq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:04:28.314598+00:00
-- url     : https://prove2.me/theorems/3d7a4673-50eb-5d46-8617-8654aa194908
-- title:
--   Cm: coe grp Eq
-- statement:
--   The Cm construction uses the coe grp Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ArchimedeanCompact/InfEmbGrpEq.lean#L51-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ArchimedeanCompact/InfEmbGrpEq.lean#L51-L52

import Definitions.hex_f2.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_InfEmbGrpEq
import Definitions.hex_a9.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_InfEmbGrpEq
import Theorems.hex_43.hex_77.Thm_UpperTheory_V_Fb_coe_grpEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Fb.coe_grpEq


set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open UpperTheory UpperTheory.V UpperTheory.V.Cm
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
variable {E a}

theorem UpperTheory.V.Cm.coe_grpEq (y : GL (Fin a) (Cinf E)) :
    (((grpEq E a y : archGroup E a) : (ArchMatrix E a)ˣ) : ArchMatrix E a) = matEq E a y.val := by sorry

attribute [defeq] UpperTheory.V.Cm.coe_grpEq
