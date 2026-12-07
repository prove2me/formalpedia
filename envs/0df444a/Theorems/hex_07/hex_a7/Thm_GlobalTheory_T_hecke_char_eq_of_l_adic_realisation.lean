-- Prove2me | Theorems.hex_07.hex_a7.Thm_GlobalTheory_T_hecke_char_eq_of_l_adic_realisation
-- name    : GlobalTheory.T.hecke_char_eq_of_l_adic_realisation
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:06:37.253846+00:00
-- url     : https://prove2.me/theorems/07a71d98-47c2-5091-81c2-f46bb2feb00e
-- title:
--   T: hecke char eq of l adic realisation
-- statement:
--   The T construction uses the hecke char eq of l adic realisation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/SixthCharacterEqualityHoldsStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/SixthCharacterEqualityHoldsStatement.lean#L11-L12

import Definitions.hex_54.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthCharacterEqualityStatement
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_04.hex_37.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_HeckeCharEqOfLAdicRealisation
import Definitions.hex_16.hex_c2.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SixthCharacterEqualityHoldsAltAlt
import Definitions.hex_e4.hex_9a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SixthCharacterEqualityHoldsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hecke_char_eq_of_l_adic_realisation : _root_.GlobalTheory.StringRepresentationDecomposition.HeckeCharEqOfLAdicRealisation' := by sorry
