-- Prove2me | Theorems.hex_02.hex_2c.Thm_GlobalTheory_SW_KernSum_bd_sum
-- name    : GlobalTheory.SW.KernSum.bd_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:44:57.852144+00:00
-- url     : https://prove2.me/theorems/022c8b3d-3ec7-5e58-8020-ab77ce2a3de7
-- title:
--   Kern Sum: bd sum
-- statement:
--   The Kern Sum construction uses the bd sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/PolyDerivConstMul.lean#L156-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/PolyDerivConstMul.lean#L156-L166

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
variable {σ : Type}
omit [FiniteDimensional ℂ W]

theorem GlobalTheory.SW.KernSum.bd_sum (P Q : MvPolynomial σ ℂ) (u : σ → W) {κ : Type} (s : Finset κ) {F : κ → W × W → ℂ}
    (hF : ∀ k p, AnalyticAt ℂ (F k) p) :
    bd P Q u (fun p => ∑ k ∈ s, F k p) = ∑ k ∈ s, bd P Q u (F k) := by sorry
