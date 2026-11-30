-- Prove2me | Theorems.hex_35.hex_14.Thm_UpperTheory_V_Cm_exists_height_le
-- name    : UpperTheory.V.Cm.exists_height_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:03:48.318342+00:00
-- url     : https://prove2.me/theorems/3514da2f-2c53-5975-9898-e802b54112bf
-- title:
--   Cm: exists height le
-- statement:
--   The Cm construction uses the exists height le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ArchimedeanCompact/GrpEqMemArchCompact.lean#L161-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ArchimedeanCompact/GrpEqMemArchCompact.lean#L161-L172

import Definitions.hex_a9.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_InfEmbGrpEq
import Definitions.hex_c4.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_GrpEqMemArchCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped ContDiff Topology
open UpperTheory UpperTheory.V UpperTheory.V.Cm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable (E a)

theorem UpperTheory.V.Cm.exists_height_le : ∃ N : ℕ, ∀ y : GL (Fin a) (Cinf E),
    AutomorphicForm.height (infGL E a y) ≤ GlobalTheory.CuspRep.height y ^ N := by sorry
