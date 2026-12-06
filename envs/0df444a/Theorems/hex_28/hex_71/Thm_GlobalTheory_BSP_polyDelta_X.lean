-- Prove2me | Theorems.hex_28.hex_71.Thm_GlobalTheory_BSP_polyDelta_X
-- name    : GlobalTheory.BSP.polyDelta_X
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T20:56:10.011585+00:00
-- url     : https://prove2.me/theorems/2871d3bd-9144-55e8-9847-8c8be792a04d
-- title:
--   BSP: poly Delta X
-- statement:
--   The BSP construction uses the poly Delta X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/DeltaStructureOfWittLengthTwoSection.lean#L173-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/DeltaStructureOfWittLengthTwoSection.lean#L173-L175

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Prism
open GlobalTheory GlobalTheory.BSP
variable (l : ℕ) {A B : Type} [CommRing A] [CommRing B]
variable {l} [hl : Fact l.Prime]

theorem GlobalTheory.BSP.polyDelta_X (D : Delta l A) (i : ℕ) :
    (polyDelta D).δ (MvPolynomial.X i) = MvPolynomial.X (i + 1) := by sorry
