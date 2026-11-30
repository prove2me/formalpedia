-- Prove2me | Theorems.hex_10.hex_af.Thm_GlobalTheory_LetterMap_coeffMap_coeff
-- name    : GlobalTheory.LetterMap.coeffMap_coeff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:44:11.135815+00:00
-- url     : https://prove2.me/theorems/10af53ec-2df8-53cb-9292-d3c8b067ce92
-- title:
--   Letter Map: coeff Map coeff
-- statement:
--   The Letter Map construction uses the coeff Map coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsLetterRingBaseChange.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsLetterRingBaseChange.lean#L19-L20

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

theorem GlobalTheory.LetterMap.coeffMap_coeff {K L : Type} [Field K] [Field L] (f : K →+* L) (g : LaurentSeries K) (m : ℤ) :
    (coeffMap f g).coeff m = f (g.coeff m) := by sorry
