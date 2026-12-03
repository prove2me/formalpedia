-- Prove2me | Theorems.hex_36.hex_0e.Thm_Gp91_GlobalTheory_TorusWeight_dC_smul_right
-- name    : Gp91.GlobalTheory.TorusWeight.dC_smul_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T19:58:35.171127+00:00
-- url     : https://prove2.me/theorems/360ec5db-2c00-535d-bf05-4eb6b2181dbb
-- title:
--   Torus Weight: d C smul right
-- statement:
--   The Torus Weight construction uses the d C smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/TorusWeightEigenAndRootShift.lean#L121-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/TorusWeightEigenAndRootShift.lean#L121-L126

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_c2.hex_ad.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_60.hex_db.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DerivedActionDiscreteSeriesProperties
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_16.hex_07.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TorusWeightEigenAndRootShift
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
noncomputable section
open Gp91.GlobalTheory Gp91.GlobalTheory.TorusWeight
open PI.UpqRep GlobalTheory.DerivedAction
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {mu : Fin (2 * r + k + 1) → ℝ}

theorem Gp91.GlobalTheory.TorusWeight.dC_smul_right (h1 : (Hpk k r)ᴴ = Hpk k r) (h2 : Hpk k r * Hpk k r = 1) (R : Rep k r) (c : ℂ)
    (Y : Mx k r) {v : R.H} (hv : v ∈ R.sm) : R.dC Y (c • v) = c • R.dC Y v := by sorry
