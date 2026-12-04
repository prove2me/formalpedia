-- Prove2me | Theorems.hex_1a.hex_57.Thm_Gp91_CompanionTheory_FamilyDerivativeExpansion_BeL_eq_zero_of_rankOne
-- name    : Gp91.CompanionTheory.FamilyDerivativeExpansion.BeL.eq_zero_of_rankOne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:49:49.507559+00:00
-- url     : https://prove2.me/theorems/1a5782bb-c228-5268-b243-17e4ec697f60
-- title:
--   Be L: eq zero of rank One
-- statement:
--   The Be L construction uses the eq zero of rank One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/BesselGapExistsFunctional.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/BesselGapExistsFunctional.lean#L20-L23

import Mathlib
import Definitions.hex_43.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LowerSmoothStability_ExistsFinStableOfMemSSup
import Definitions.hex_d2.hex_df.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorMomentEstimate
import Definitions.hex_69.hex_4c.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselGapIntegrabilityStatement
import Definitions.hex_4a.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselNeZeroOfCyclicOrbit
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_2b.hex_f6.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselGapExistsFunctional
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
open Gp91.CompanionTheory Gp91.CompanionTheory.FamilyDerivativeExpansion Gp91.CompanionTheory.FamilyDerivativeExpansion.BeL

theorem Gp91.CompanionTheory.FamilyDerivativeExpansion.BeL.eq_zero_of_rankOne {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {a : W}
    (h : (innerSL ℂ a).smulRight a = 0) : a = 0 := by sorry
