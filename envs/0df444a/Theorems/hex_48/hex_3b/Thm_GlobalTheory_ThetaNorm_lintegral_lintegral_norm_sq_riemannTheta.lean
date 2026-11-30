-- Prove2me | Theorems.hex_48.hex_3b.Thm_GlobalTheory_ThetaNorm_lintegral_lintegral_norm_sq_riemannTheta
-- name    : GlobalTheory.ThetaNorm.lintegral_lintegral_norm_sq_riemannTheta
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:00:46.731644+00:00
-- url     : https://prove2.me/theorems/483bfa33-bd82-59af-a8ea-be06cab551a2
-- title:
--   Theta Norm: lintegral lintegral norm sq riemann Theta
-- statement:
--   The Theta Norm construction uses the lintegral lintegral norm sq riemann Theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/LintegralLintegralNormSqRiemannTheta.lean#L118-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/LintegralLintegralNormSqRiemannTheta.lean#L118-L156

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_87.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_UnfoldZn
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_12.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_NormSqRiemannThetaMulExpPeriodic
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LintegralLintegralNormSqRiemannTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Matrix MeasureTheory
open scoped Real MatrixOrder
noncomputable section
open GlobalTheory GlobalTheory.ThetaNorm

theorem GlobalTheory.ThetaNorm.lintegral_lintegral_norm_sq_riemannTheta {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : IsSiegel τ) (a b : Fin g → ℝ) :
    ∫⁻ y in Set.univ.pi fun _ : Fin g => Set.Ico (0 : ℝ) 1,
      ∫⁻ x in Set.univ.pi fun _ : Fin g => Set.Ico (0 : ℝ) 1, ENNReal.ofReal
        (‖riemannTheta a b τ ((fun i => (x i : ℂ)) + τ *ᵥ fun i => (y i : ℂ))‖ ^ 2 *
          Real.exp (-2 * π * (y ⬝ᵥ τ.map Complex.im *ᵥ y))) =
      ENNReal.ofReal (Real.sqrt (2 ^ g * (τ.map Complex.im).det))⁻¹ := by sorry
