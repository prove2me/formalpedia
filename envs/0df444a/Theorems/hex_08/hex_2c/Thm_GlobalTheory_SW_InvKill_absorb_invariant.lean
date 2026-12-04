-- Prove2me | Theorems.hex_08.hex_2c.Thm_GlobalTheory_SW_InvKill_absorb_invariant
-- name    : GlobalTheory.SW.InvKill.absorb_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:44:38.390164+00:00
-- url     : https://prove2.me/theorems/082cb05b-fa54-51d5-8fa3-cbe4ec8d82dc
-- title:
--   Inv Kill: absorb invariant
-- statement:
--   The Inv Kill construction uses the absorb invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/InvariantPolyDerivKillsDoubledHeatSolution.lean#L106-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/InvariantPolyDerivKillsDoubledHeatSolution.lean#L106-L128

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiablePolyDeriv
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_a6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivEqSumList
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_InvariantPolynomialEqAevalPairingsStatement
import Definitions.hex_38.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivPairingEqZeroOfIsHeatStatement
import Definitions.hex_a6.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_InvariantPolyDerivKillsDoubledHeatSolution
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
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.InvKill
noncomputable section
open MvPolynomial
variable {ι σ W : Type} [Fintype σ] [DecidableEq σ] [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem GlobalTheory.SW.InvKill.absorb_invariant {K : (σ → ℂ) → ℂ} (hK : Differentiable ℂ K) {Q p : MvPolynomial σ ℂ}
    (hp : ∀ F : (σ → ℂ) → ℂ, Differentiable ℂ F →
      polyDeriv Q (crdDir σ) (fun x => K x * F x) 0 = polyDeriv p (crdDir σ) F 0)
    (S : (σ → ℂ) → σ → ℂ) (S' : (σ → ℂ) →L[ℂ] (σ → ℂ)) (hS : ∀ x y, x ⬝ᵥ S y = S' x ⬝ᵥ y)
    (hQ : ∀ y, eval (S y) Q = eval y Q) (hK' : ∀ x, K (S' x) = K x) (y : σ → ℂ) :
    eval (S y) p = eval y p := by sorry
