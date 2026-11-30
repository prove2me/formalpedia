-- Prove2me | Theorems.hex_14.hex_3a.Thm_GlobalTheory_CharpolyFrobDense_coeffCont_X_sub_C
-- name    : GlobalTheory.CharpolyFrobDense.coeffCont_X_sub_C
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:43:45.13132+00:00
-- url     : https://prove2.me/theorems/143a1d49-8139-5ca6-b215-6d35f5bf1930
-- title:
--   Charpoly Frob Dense: coeff Cont X sub C
-- statement:
--   The Charpoly Frob Dense construction uses the coeff Cont X sub C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharpolyEqRankPartMul.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharpolyEqRankPartMul.lean#L24-L33

import Mathlib
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_70.hex_b5.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_NoLocalInvariants
import Definitions.hex_56.hex_3e.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_LocalInvariantsOfColumns
import Definitions.hex_7c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCharpolyCoeffOfMatrix
import Definitions.hex_81.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyEqRankPartMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.CharpolyFrobDense

theorem GlobalTheory.CharpolyFrobDense.coeffCont_X_sub_C {Γ K : Type} [TopologicalSpace Γ] [CommRing K] [TopologicalSpace K]
    [IsTopologicalRing K] {a : Γ → K} (ha : Continuous a) :
    CoeffCont fun g => (X - C (a g)) := by sorry
