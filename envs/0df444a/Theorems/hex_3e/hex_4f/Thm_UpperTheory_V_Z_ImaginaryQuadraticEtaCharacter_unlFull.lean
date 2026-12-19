-- Prove2me | Theorems.hex_3e.hex_4f.Thm_UpperTheory_V_Z_ImaginaryQuadraticEtaCharacter_unlFull
-- name    : UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.unlFull
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T09:54:49.20343+00:00
-- url     : https://prove2.me/theorems/3e4f07fd-cbd5-5178-a8b4-0e587752eb3e
-- title:
--   Imaginary Quadratic Eta Character: unl Full
-- statement:
--   The Imaginary Quadratic Eta Character construction uses the unl Full property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LeviSmoothLocalization/PrincipalSeriesMatching/UnlFull.lean#L102-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LeviSmoothLocalization/PrincipalSeriesMatching/UnlFull.lean#L102-L106

import Definitions.hex_6c.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_WinUpDown
import Definitions.hex_6c.hex_cc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalDoubleCosets_OfSupportHolds
import Definitions.hex_37.hex_50.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalIdeles_UnlSph
import Definitions.hex_e9.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalFieldTwoVocabulariesDictionaryStatement
import Definitions.hex_5d.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_UnlFull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.TypeTwo GlobalTheory.ThetaGL GlobalTheory.LocGL
open GlobalTheory.TypeTwo.PowIrrProof
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter

theorem UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.unlFull : UnlFull := by sorry
