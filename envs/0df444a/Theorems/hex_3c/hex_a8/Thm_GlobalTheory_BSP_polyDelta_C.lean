-- Prove2me | Theorems.hex_3c.hex_a8.Thm_GlobalTheory_BSP_polyDelta_C
-- name    : GlobalTheory.BSP.polyDelta_C
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T20:55:35.26265+00:00
-- url     : https://prove2.me/theorems/3ca82860-8949-5bca-a430-59719de59cf6
-- title:
--   BSP: poly Delta C
-- statement:
--   The BSP construction uses the poly Delta C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/DeltaStructureOfWittLengthTwoSection.lean#L169-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/DeltaStructureOfWittLengthTwoSection.lean#L169-L171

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

theorem GlobalTheory.BSP.polyDelta_C (D : Delta l A) (a : A) :
    (polyDelta D).δ (MvPolynomial.C a) = MvPolynomial.C (D.δ a) := by sorry
