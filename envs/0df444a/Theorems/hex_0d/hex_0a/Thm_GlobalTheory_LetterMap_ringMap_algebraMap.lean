-- Prove2me | Theorems.hex_0d.hex_0a.Thm_GlobalTheory_LetterMap_ringMap_algebraMap
-- name    : GlobalTheory.LetterMap.ringMap_algebraMap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:28:01.004466+00:00
-- url     : https://prove2.me/theorems/0d0afbbe-e726-51c2-86f6-08c9b171285a
-- title:
--   Letter Map: ring Map algebra Map
-- statement:
--   The Letter Map construction uses the ring Map algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsLetterRingBaseChange.lean#L84-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsLetterRingBaseChange.lean#L84-L87

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_61.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsLetterRingBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
noncomputable section
open GlobalTheory GlobalTheory.LetterMap
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.LetterMap.ringMap_algebraMap (Dw : Datum H) {K L : Type} [Field K] [Field L] (f : K →+* L)
    (P : MvPolynomial (ArcLt Dw) (LaurentSeries K)) :
    ringMap Dw f (algebraMap _ _ P) = algebraMap _ (ArcS Dw L) (MvPolynomial.map (coeffMap f) P) := by sorry
