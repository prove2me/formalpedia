-- Prove2me | Theorems.hex_38.hex_fc.Thm_GlobalTheory_OriginBox_vtxExp_frame
-- name    : GlobalTheory.OriginBox.vtxExp_frame
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:26:50.023706+00:00
-- url     : https://prove2.me/theorems/38fccac5-0efd-5a96-85b9-a18baa17b46d
-- title:
--   Origin Box: vtx Exp frame
-- statement:
--   The Origin Box construction uses the vtx Exp frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AuxiliaryVectorUniformizerExponent.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AuxiliaryVectorUniformizerExponent.lean#L44-L48

import Mathlib
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_8c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryVectorUniformizerExponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.OriginBox
open GlobalTheory.FunObj GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx
variable {k : Type*} [Field k]
variable (G : Grid k)
variable [ValuativeRel k]
variable {G}
omit [ValuativeRel k]

theorem GlobalTheory.OriginBox.vtxExp_frame (a a' : ℤ) {t c b : ℕ} (h : t + c = b) (y : Fin t ⊕ Fin c) :
    vtxExp a a' c t (frame h y) = auxiliaryVectorUniformizerExponent a a' c y := by sorry
