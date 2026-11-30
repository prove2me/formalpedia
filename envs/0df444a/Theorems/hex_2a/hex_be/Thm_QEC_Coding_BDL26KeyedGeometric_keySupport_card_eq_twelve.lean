-- Prove2me | Theorems.hex_2a.hex_be.Thm_QEC_Coding_BDL26KeyedGeometric_keySupport_card_eq_twelve
-- name    : QEC.Coding.BDL26KeyedGeometric.keySupport_card_eq_twelve
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T05:01:56.619218+00:00
-- url     : https://prove2.me/theorems/2abe6729-4042-4b6b-995e-e3fd92e1d752
-- title:
--   BDL26 Keyed Geometric: key Support card eq twelve
-- statement:
--   The union support has exactly twelve domain variables, including collapsed images.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/KeyedGeometricProbability.lean#L184-L205
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/KeyedGeometricProbability.lean#L184-L205

import Definitions.hex_ba.hex_ce.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_KeyedGeometricEvents
import Definitions.hex_ff.hex_52.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_ProbabilityDecay
import Definitions.hex_49.hex_1f.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_ConcreteParameters
import Definitions.hex_3a.hex_1b.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_KeyedGeometricProbability
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26KeyedGeometric
open BDL26FiniteTannerSquare BDL26BoundedValence BDL26ReplacementEmbedding
open BDL26RandomPerturbation
open QEC.Coding.ProbabilisticConstruction
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open MeasureTheory ProbabilityTheory
open BDL26FiniteTannerSquare
open QEC.Coding.ProbabilisticConstruction
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open MeasureTheory

theorem QEC.Coding.BDL26KeyedGeometric.keySupport_card_eq_twelve (P : TannerSquarePresentation) (key : Triangle P → ℕ)
    (hk : Function.Injective key) (J : Vertex P → Space) (radius : ℝ)
    (e : KeyEvent P key hk J radius) : (keySupport P key hk J radius e).card = 12 := by sorry
