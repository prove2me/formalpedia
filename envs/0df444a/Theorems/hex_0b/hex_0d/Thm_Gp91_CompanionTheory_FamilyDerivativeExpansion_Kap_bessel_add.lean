-- Prove2me | Theorems.hex_0b.hex_0d.Thm_Gp91_CompanionTheory_FamilyDerivativeExpansion_Kap_bessel_add
-- name    : Gp91.CompanionTheory.FamilyDerivativeExpansion.Kap.bessel_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T15:26:02.119693+00:00
-- url     : https://prove2.me/theorems/0b0dd14c-c1f0-5bab-a79d-e9e753bdbefe
-- title:
--   Kap: bessel add
-- statement:
--   The Kap construction uses the bessel add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/TensorMomentEstimate.lean#L40-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/TensorMomentEstimate.lean#L40-L57

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_36.hex_5b.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DiscreteSeriesUnitarySmoothBasicStatement
import Definitions.hex_6f.hex_c6.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_FrepDiscreteSeriesSumStatement
import Definitions.hex_71.hex_43.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorRawOfFrepStatement
import Definitions.hex_f5.hex_eb.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_ExistsKTypeNonzeroBesselStatement
import Definitions.hex_7d.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UhMeasurableSet
import Definitions.hex_f2.hex_08.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselSumDecompositionStatement
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_d2.hex_df.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorMomentEstimate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open Gp91.CompanionTheory Gp91.CompanionTheory.FamilyDerivativeExpansion Gp91.CompanionTheory.FamilyDerivativeExpansion.Kap

theorem Gp91.CompanionTheory.FamilyDerivativeExpansion.Kap.bessel_add {k r : ℕ} {R : Rep k r} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [CompleteSpace Wp] {z : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (Wp →L[ℂ] Wp)} {A A' : R.H → Wp}
    (h : IsBes R z π A) (h' : IsBes R z π A') : IsBes R z π (fun v => A v + A' v) := by sorry
