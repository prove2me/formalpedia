-- Prove2me | solution 1 for Gp91.GlobalTheory.MomLem8.transpose_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:22.898229+00:00
-- url     : https://prove2.me/submissions/6aec705d-542c-42b0-83e1-a8fc2007e467

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_6c.hex_74.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_NormSqIntegralInnerWeightLeImports
import Definitions.hex_e5.hex_24.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorMomentTransferStatement
import Definitions.hex_35.hex_e6.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_QuotientMeasureAeMemAndMeasurableBesselModelStatement
import Definitions.hex_e7.hex_78.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_SumNormSqHermTranslatesOrthonormalImports
import Definitions.hex_14.hex_66.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_FrepDiscreteSeriesSum
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_5d.hex_d3.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorMomentWeighted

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
open Gp91.GlobalTheory Gp91.GlobalTheory.MomLem8
namespace Gp91.GlobalTheory.MomLem8
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] (Γ : Matrix ι ι ℂ) (hH : Γᴴ = Γ)
    (h2 : Γ * Γ = 1) : Γᵀ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have : (Γᵀ)ᴴ = Γᵀ := by
    rw [show (Γᵀ)ᴴ = (Γᴴ)ᵀ from rfl, hH]
  rw [this, ← Matrix.transpose_mul, h2, Matrix.transpose_one]
end Gp91.GlobalTheory.MomLem8
