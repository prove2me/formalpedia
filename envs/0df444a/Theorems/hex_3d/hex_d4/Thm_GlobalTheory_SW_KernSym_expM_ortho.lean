-- Prove2me | Theorems.hex_3d.hex_d4.Thm_GlobalTheory_SW_KernSym_expM_ortho
-- name    : GlobalTheory.SW.KernSym.expM_ortho
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:45:13.707792+00:00
-- url     : https://prove2.me/theorems/3dd4d2a5-f9c1-58f8-ac7d-584ad8ebacde
-- title:
--   Kern Sym: exp M ortho
-- statement:
--   The Kern Sym construction uses the exp M ortho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/KernInvariantSymmPos.lean#L117-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/KernInvariantSymmPos.lean#L117-L155

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_a6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivEqSumList
import Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.KernSym
noncomputable section
variable {r : ℕ}
local notation "Mat" => Matrix (Fin r) (Fin r) ℂ

theorem GlobalTheory.SW.KernSym.expM_ortho {t : ℝ} (ht : t ≠ 0) {G S x : Mat} (hS : S * S = 1) (hSt : Sᵀ = S)
    (hx : xᵀ * G * cj x = S) :
    expM (-(I * t)) G (-S) x⁻¹ (cj x)⁻¹ = (t : ℂ) • (1 : Mat) := by sorry
