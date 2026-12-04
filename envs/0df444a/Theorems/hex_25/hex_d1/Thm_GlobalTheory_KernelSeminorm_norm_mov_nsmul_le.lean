-- Prove2me | Theorems.hex_25.hex_d1.Thm_GlobalTheory_KernelSeminorm_norm_mov_nsmul_le
-- name    : GlobalTheory.KernelSeminorm.norm_mov_nsmul_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:34:00.390587+00:00
-- url     : https://prove2.me/theorems/25d1b5c8-53f5-519d-a2f5-c8fa482edb62
-- title:
--   Kernel Seminorm: norm mov nsmul le
-- statement:
--   The Kernel Seminorm construction uses the norm mov nsmul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaGrowthOfThetaSquareIntegrable.lean#L348-L362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaGrowthOfThetaSquareIntegrable.lean#L348-L362

import Mathlib
import Definitions.hex_03.hex_8a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaKernelGrowth
import Definitions.hex_97.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HermitianSymplecticScalars
import Definitions.hex_5c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralCompactLe
import Definitions.hex_74.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsModGrowthExpLeNormInfPow
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_b2.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaGrowthOfThetaSquareIntegrable
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open scoped Topology Pointwise ENNReal NNReal TensorProduct
open GlobalTheory GlobalTheory.KernelSeminorm
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis GlobalTheory.ThetaGrowth GlobalTheory.Grow GlobalTheory.Size
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {μ : Measure (WO S T)} {𝓕 : Set (WO S T)}

theorem GlobalTheory.KernelSeminorm.norm_mov_nsmul_le {CS CT m κ : ℝ} (hCS : ∀ g : GA D S, normInf θ S g ≤ CS * height S g)
    (hCT : ∀ h : GA D T, normInf θ T h ≤ CT * height T h) (g : GA D S) (h : GA D T) {n : ℕ}
    (hn : (n : ℝ) ≤ m * (height S g * height T h)) {u : RW T S} (hu : ‖u‖ ≤ κ) :
    ‖mov θ g⁻¹ h⁻¹ (n • u)‖ ≤ ‖CT‖ * (m * κ) * ‖CS‖ * (height S g * height T h) ^ 2 := by sorry
