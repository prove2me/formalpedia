-- Prove2me | Theorems.hex_18.hex_0b.Thm_GlobalTheory_HCAlphaGL_continuous_translate
-- name    : GlobalTheory.HCAlphaGL.continuous_translate
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T17:44:53.16721+00:00
-- url     : https://prove2.me/theorems/180b851f-9f2f-5e09-ba1d-c6a60856c5cb
-- title:
--   HCAlpha GL: continuous translate
-- statement:
--   The HCAlpha GL construction uses the continuous translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraExistsReproducingTestFunctionGL.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraExistsReproducingTestFunctionGL.lean#L17-L26

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_de.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZeroMemSphSpace
import Definitions.hex_01.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarishChandraReproducingFunctionGLinfinityStatement
import Definitions.hex_87.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraExistsReproducingTestFunctionGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.HCAlphaGL
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.HCAlphaGL.continuous_translate (φ : Sm E a) (g : GA E a) :
    Continuous fun y : GL (Fin a) (Cinf E) => φ.1 (g * infGL E a y) := by sorry
