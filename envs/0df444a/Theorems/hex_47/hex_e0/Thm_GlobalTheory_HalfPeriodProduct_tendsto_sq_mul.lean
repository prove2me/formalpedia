-- Prove2me | Theorems.hex_47.hex_e0.Thm_GlobalTheory_HalfPeriodProduct_tendsto_sq_mul
-- name    : GlobalTheory.HalfPeriodProduct.tendsto_sq_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:53:31.046208+00:00
-- url     : https://prove2.me/theorems/47e0a1a4-0be3-4d73-a3f0-e8921924e9d5
-- title:
--   Half Period Product: tendsto sq mul
-- statement:
--   The Half Period Product construction uses the tendsto sq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/WeierstrassPSuperlatticeHalfPeriodProd.lean#L105-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/WeierstrassPSuperlatticeHalfPeriodProd.lean#L105-L118

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_be.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EllipticOnePole
import Definitions.hex_a2.hex_76.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_IsogenyP
import Definitions.hex_b1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeierstrassPSuperlatticeHalfPeriodProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open GlobalTheory GlobalTheory.HalfPeriodProduct
open Formalism.L2.Th1.F

theorem GlobalTheory.HalfPeriodProduct.tendsto_sq_mul (M : PeriodPair) (c : ℂ) :
    Tendsto (fun z => z ^ 2 * (M.weierstrassP z - c)) (𝓝[≠] 0) (𝓝 1) := by sorry
