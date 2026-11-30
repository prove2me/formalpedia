-- Prove2me | Theorems.hex_03.hex_e3.Thm_GlobalTheory_Hk_exists_lFam_ray
-- name    : GlobalTheory.Hk.exists_lFam_ray
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:01:15.098922+00:00
-- url     : https://prove2.me/theorems/03e3b6d1-43e8-5fb6-b575-7ec63ad42a5b
-- title:
--   Hk: exists l Fam ray
-- statement:
--   The Hk construction uses the exists l Fam ray property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsLFamRay.lean#L73-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsLFamRay.lean#L73-L128

import Mathlib
import Definitions.hex_40.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LamIdealOfNotPrimePow
import Definitions.hex_8e.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteIdealsIn
import Definitions.hex_fc.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayCountThetaFibreCount
import Definitions.hex_3e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SumLamIdealLe
import Definitions.hex_e0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConvRealChar
import Definitions.hex_ce.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ClassNumberLeAbsDiscrOfFinrankEqTwo
import Definitions.hex_eb.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegralOfMemRayI
import Definitions.hex_60.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsImagQuadIntegers
import Definitions.hex_23.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassNumberBounds
import Definitions.hex_be.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLFamRay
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
open GlobalTheory GlobalTheory.Hk

theorem GlobalTheory.Hk.exists_lFam_ray : ∀ d M : ℕ, d.Prime → d % 4 = 3 → 100 ≤ d → 3 ≤ M → ∃ 𝓕 : LFam, 𝓕.B = (4 * (d : ℝ) * (M : ℝ) ^ 2) ∧
    ∀ p : ℕ, p.Prime → 𝓕.lam 0 p ≠ 0 → GlobalTheory.Mem.An.NormOne d M p := by sorry
