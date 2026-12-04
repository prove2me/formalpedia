-- Prove2me | Theorems.hex_06.hex_59.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_good_dz
-- name    : Formalism.FourierDecayAlt.P.SliceIntegralLemmas.good_dz
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:17:31.997623+00:00
-- url     : https://prove2.me/theorems/065918b4-b8ab-5e73-bd2e-fd9c32490c0d
-- title:
--   Slice Integral Lemmas: good dz
-- statement:
--   The Slice Integral Lemmas construction uses the good dz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GoodCongr.lean#L66-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GoodCongr.lean#L66-L76

import Definitions.hex_e2.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtInt
import Definitions.hex_02.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GoodCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SliceIntegralLemmas
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem Formalism.FourierDecayAlt.P.SliceIntegralLemmas.good_dz {Φ : X → V1 E} (h : Good Φ) : Good (dzF Φ) := by sorry
