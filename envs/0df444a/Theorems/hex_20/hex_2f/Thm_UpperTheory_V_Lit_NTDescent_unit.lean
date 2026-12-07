-- Prove2me | Theorems.hex_20.hex_2f.Thm_UpperTheory_V_Lit_NTDescent_unit
-- name    : UpperTheory.V.Lit.NTDescent.unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:43:03.129476+00:00
-- url     : https://prove2.me/theorems/202f7e1c-5639-5364-81c4-eb0f598cc88f
-- title:
--   NTDescent: unit
-- statement:
--   The NTDescent construction uses the unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/UnitaryDescent/DescentUnitaryOfUnit.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/UnitaryDescent/DescentUnitaryOfUnit.lean#L25-L26

import Definitions.hex_2b.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_UnitaryDescent_NTDescent
import Definitions.hex_70.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnramifiedNonsplitExistsConjInvolutionUniformiseStatement
import Definitions.hex_f7.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryDoubleCosetOfGLintDoubleCoset
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_e1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceUnitaryLocalPointsEquivGL
import Definitions.hex_6a.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_UnitaryDescent_DescentUnitaryOfUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC Formalism.UG UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.Desc

theorem UpperTheory.V.Lit.NTDescent.unit (h : NTDescent) : NTDescentU := by sorry
