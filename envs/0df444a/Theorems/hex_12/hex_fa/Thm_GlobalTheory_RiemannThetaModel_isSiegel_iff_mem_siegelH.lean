-- Prove2me | Theorems.hex_12.hex_fa.Thm_GlobalTheory_RiemannThetaModel_isSiegel_iff_mem_siegelH
-- name    : GlobalTheory.RiemannThetaModel.isSiegel_iff_mem_siegelH
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T19:22:28.568679+00:00
-- url     : https://prove2.me/theorems/12fa8a34-1d96-4b58-a7fb-b4f41321c031
-- title:
--   Riemann Theta Model: is Siegel iff mem siegel H
-- statement:
--   The Riemann Theta Model construction uses the is Siegel iff mem siegel H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/NormSqRiemannThetaMulExpPeriodic.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/NormSqRiemannThetaMulExpPeriodic.lean#L21-L23

import Mathlib
import Definitions.hex_69.hex_88.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsEventuallyNormRiemannThetaTermLe
import Definitions.hex_a0.hex_03.Def_ReciprocityTheory_ThetaQuasiPeriods_Change
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_12.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_NormSqRiemannThetaMulExpPeriodic
import Theorems.hex_a3.hex_26.Thm_GlobalTheory_isSiegel_iff_mem_siegelH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Matrix
open scoped Real
noncomputable section
open GlobalTheory GlobalTheory.RiemannThetaModel
variable {ι : Type*} [Fintype ι]

theorem GlobalTheory.RiemannThetaModel.isSiegel_iff_mem_siegelH {Ω : Matrix ι ι ℂ} :
    IsSiegel Ω ↔ Ω ∈ ReciprocityTheory.PTheta.SiegelH ι := by sorry
