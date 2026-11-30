-- Prove2me | Theorems.hex_2c.hex_f6.Thm_UpperTheory_V_Cm_infGL_entry
-- name    : UpperTheory.V.Cm.infGL_entry
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:02:43.37423+00:00
-- url     : https://prove2.me/theorems/2cf66a61-de79-5fef-8afd-2769796aa783
-- title:
--   Cm: inf GL entry
-- statement:
--   The Cm construction uses the inf GL entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ArchimedeanCompact/InfEmbGrpEq.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ArchimedeanCompact/InfEmbGrpEq.lean#L63-L65

import Definitions.hex_f2.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_InfEmbGrpEq
import Definitions.hex_a9.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_InfEmbGrpEq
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

theorem UpperTheory.V.Cm.infGL_entry (y : GL (Fin a) (Cinf E)) (i j : Fin a) : ((infGL E a y).val i j).1 = infEq E (y.val i j) := by sorry
