-- Prove2me | Theorems.hex_2d.hex_bf.Thm_GlobalTheory_CompanionTheory_WcVol_measure_modulus_le
-- name    : GlobalTheory.CompanionTheory.WcVol.measure_modulus_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:56:58.146109+00:00
-- url     : https://prove2.me/theorems/2dbf2b71-b508-5725-ac57-32e9389e8a42
-- title:
--   Wc Vol: measure modulus le
-- statement:
--   The Wc Vol construction uses the measure modulus le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilCharacterTwistNontrivialGalois.lean#L20-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilCharacterTwistNontrivialGalois.lean#L20-L50

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_53.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSmoothCharCompNorm
import Definitions.hex_ed.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WcEqZero
import Definitions.hex_1b.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilCharacterTwistNontrivialGalois
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_d5.Thm_GlobalTheory_LBC_IsTwInt_conj
import Theorems.hex_23.hex_e7.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_map_conj_eq
import Theorems.hex_3d.hex_21.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_modulus_algebraMap
import Theorems.hex_28.hex_1b.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_modulus_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
open GlobalTheory.CompanionTheory.WcB
open scoped Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WcVol
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep (eq_one_or_eq_conj conj map_conj_eq continuous_conj modulus_algebraMap modulus_conj)

theorem GlobalTheory.CompanionTheory.WcVol.measure_modulus_le (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (R : ℝ) (hR : 0 < R) :
    μ {w : E | (modulus w : ℝ) ≤ R} ≤
      ENNReal.ofReal ((μ (valBall E 0 : Set E)).toReal * R) := by sorry
