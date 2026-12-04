-- Prove2me | Theorems.hex_2c.hex_c5.Thm_GlobalTheory_SW_KernSum_exists_majorant
-- name    : GlobalTheory.SW.KernSum.exists_majorant
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:44:40.54449+00:00
-- url     : https://prove2.me/theorems/2cc52be9-b644-5524-8b65-14df21a4e518
-- title:
--   Kern Sum: exists majorant
-- statement:
--   The Kern Sum construction uses the exists majorant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/PolyDerivConstMul.lean#L58-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/PolyDerivConstMul.lean#L58-L114

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
import Definitions.hex_fb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivConstMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate Real Topology
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.KernSum
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

theorem GlobalTheory.SW.KernSum.exists_majorant {ι : Type} (A : ι → ℂ) (B : ι → W →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (h : ∀ v, Summable fun i => A i * cexp (B i v v)) (R : ℝ) :
    ∃ u : ι → ℝ, Summable u ∧ ∀ i v, ‖v‖ ≤ R → ‖A i * cexp (B i v v)‖ ≤ u i := by sorry
