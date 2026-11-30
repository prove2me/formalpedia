-- Prove2me | Theorems.hex_1a.hex_41.Thm_GlobalTheory_Hk_ShortInt_sum_est
-- name    : GlobalTheory.Hk.ShortInt.sum_est
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:01:21.20826+00:00
-- url     : https://prove2.me/theorems/1a415a0d-4c7b-5d0b-8ce9-9a69661f25f4
-- title:
--   Short Int: sum est
-- statement:
--   The Short Int construction uses the sum est property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TrivialClassShortInterval.lean#L144-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TrivialClassShortInterval.lean#L144-L164

import Mathlib
import Definitions.hex_40.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LamIdealOfNotPrimePow
import Definitions.hex_02.hex_02.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassLFunctionZeroFreeRegionStatement
import Definitions.hex_34.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassLFunctionUniqueSimpleExceptionalZeroStatement
import Definitions.hex_88.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassFamilyPsiWithExceptionalZeroStatement
import Definitions.hex_b4.hex_37.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRayClassLFunctionRealZeroFarFromOneStatement
import Definitions.hex_ee.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrivialClassShortInterval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex ArithmeticFunction MeasureTheory Filter Topology NumberField GlobalTheory.Hk GlobalTheory.Mem
open scoped Classical
open GlobalTheory GlobalTheory.Hk GlobalTheory.Hk.ShortInt

theorem GlobalTheory.Hk.ShortInt.sum_est (𝓕 : LFam) (Z : AddChar 𝓕.G ℂ → Finset ℝ) (u E : ℝ) (hu : 0 ≤ u) (hE : 0 ≤ E)
    (h : ∀ χ : AddChar 𝓕.G ℂ, ‖𝓕.psi χ u - (if χ = 1 then (u : ℂ) else 0) +
      ∑ β ∈ Z χ, (u : ℂ) ^ (β : ℂ) / (β : ℂ)‖ ≤ E) :
    |(Fintype.card 𝓕.G : ℝ) * ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, 𝓕.lam 0 n - u +
      ∑ χ, ∑ β ∈ Z χ, u ^ β / β| ≤ 𝓕.B * E := by sorry
