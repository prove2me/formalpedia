-- Prove2me | Theorems.hex_29.hex_88.Thm_GlobalTheory_RSJ_Model_rowAct_ratGL_mul
-- name    : GlobalTheory.RSJ.Model.rowAct_ratGL_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:23:50.361622+00:00
-- url     : https://prove2.me/theorems/2988abdd-30dc-56e7-bdba-dd09ffb4e0d7
-- title:
--   Model: row Act rat GL mul
-- statement:
--   The Model construction uses the row Act rat GL mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NegOneNotMemNatLat.lean#L73-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NegOneNotMemNatLat.lean#L73-L79

import Mathlib
import Definitions.hex_88.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ZintZero
import Definitions.hex_50.hex_14.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NegOneNotMemNatLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.RSJ GlobalTheory.RSJ.Model
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
omit [IsTotallyComplex E]

theorem GlobalTheory.RSJ.Model.rowAct_ratGL_mul (ξ : Fin a → E) (γ : GL (Fin a) E) (g : GA E a) :
    rowAct ξ (ratGL E a γ * g) = rowAct (Matrix.vecMul ξ (γ : Matrix (Fin a) (Fin a) E)) g := by sorry
