-- Prove2me | Theorems.hex_3a.hex_4d.Thm_GlobalTheory_GoodTop_corrC_comp_holo
-- name    : GlobalTheory.GoodTop.corrC_comp_holo
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:19:59.198583+00:00
-- url     : https://prove2.me/theorems/3a4dbf0a-1b4a-593c-b1f6-4de6ed4c115c
-- title:
--   Good Top: corr C comp holo
-- statement:
--   The Good Top construction uses the corr C comp holo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransgressionTopCoeffCompHolomorphicJacobianSq.lean#L103-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransgressionTopCoeffCompHolomorphicJacobianSq.lean#L103-L166

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_db.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedTopChernCoeffLinearSubstitutionStatement
import Definitions.hex_d0.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtingerDerivsCompHolomorphicPullbackDz
import Definitions.hex_a1.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransgressionTopCoeffCompHolomorphicJacobianSq
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.ChartGlue GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix ComplexConjugate
open GlobalTheory GlobalTheory.GoodTop
open CorrHolo
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ContDiff Matrix ComplexConjugate

theorem GlobalTheory.GoodTop.corrC_comp_holo {n : ℕ} {r : Type} [Fintype r]
    [DecidableEq r] {ρ : _root_.ReciprocityTheory.L2DbarEstimates.V n → ℝ} {G₀ G₁ : _root_.ReciprocityTheory.L2DbarEstimates.V n → Matrix r r ℂ}
    {φ : _root_.ReciprocityTheory.L2DbarEstimates.V n → _root_.ReciprocityTheory.L2DbarEstimates.V n} {w : _root_.ReciprocityTheory.L2DbarEstimates.V n} (hφ : ContDiffAt ℂ 2 φ w)
    (hρ : DifferentiableAt ℝ ρ (φ w))
    (h₀ : _root_.GlobalTheory.HermFrame.MContDiffAt 2 G₀ (φ w)) (u₀ : IsUnit (G₀ (φ w)).det)
    (h₁ : _root_.GlobalTheory.HermFrame.MContDiffAt 2 G₁ (φ w))
    (u₁ : IsUnit (G₁ (φ w)).det) :
    _root_.GlobalTheory.GoodTop.corrC (fun x => ρ (φ x)) (fun x => G₀ (φ x)) (fun x => G₁ (φ x)) w =
      ((‖(fderiv ℂ φ w).det‖ ^ 2 : ℝ) : ℂ) * _root_.GlobalTheory.GoodTop.corrC ρ G₀ G₁ (φ w) := by sorry
