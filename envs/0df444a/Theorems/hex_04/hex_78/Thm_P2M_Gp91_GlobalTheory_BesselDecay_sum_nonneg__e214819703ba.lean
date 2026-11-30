-- Prove2me | Theorems.hex_04.hex_78.Thm_P2M_Gp91_GlobalTheory_BesselDecay_sum_nonneg__e214819703ba
-- name    : P2M_Gp91_GlobalTheory_BesselDecay_sum_nonneg__e214819703ba
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:15:01.222784+00:00
-- url     : https://prove2.me/theorems/0478abaa-a773-5219-8e29-65ed926c1642
-- title:
--   P2 M Gp91 Global Theory Bessel Decay sum nonneg  e214819703ba: P2 M Gp91 Global Theory Bessel Decay sum nonneg  e214819703ba
-- statement:
--   The P2 M Gp91 Global Theory Bessel Decay sum nonneg  e214819703ba construction uses the P2 M Gp91 Global Theory Bessel Decay sum nonneg  e214819703ba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/SumNonneg.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/SumNonneg.lean#L26-L30

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_b5.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_ZhatNormLinearBound
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_27.hex_1a.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_SumNonneg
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
open Gp91.GlobalTheory Gp91.GlobalTheory.BesselDecay

theorem P2M_Gp91_GlobalTheory_BesselDecay_sum_nonneg__e214819703ba {α : Type} (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (L : List α) : 0 ≤ (L.map f).sum := by sorry

alias «Gp91».«GlobalTheory».«BesselDecay».«sum_nonneg'» := P2M_Gp91_GlobalTheory_BesselDecay_sum_nonneg__e214819703ba
