-- Prove2me | Theorems.hex_45.hex_de.Thm_GlobalTheory_KeyNormalForm_weight_eq
-- name    : GlobalTheory.KeyNormalForm.weight_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:49:07.537804+00:00
-- url     : https://prove2.me/theorems/45de8da8-4ecb-5353-a1e8-950c2fb9ebb4
-- title:
--   Key Normal Form: weight eq
-- statement:
--   The Key Normal Form construction uses the weight eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/NormalFormOfParts.lean#L182-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/NormalFormOfParts.lean#L182-L200

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LintegralLintegralNormSqRiemannTheta
import Definitions.hex_1d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemicharacterSqEqOneOfSymmetric
import Definitions.hex_1d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormalFormOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.KeyNormalForm
open Complex Matrix
variable {g : ℕ}

theorem GlobalTheory.KeyNormalForm.weight_eq {τ : Matrix (Fin g) (Fin g) ℂ} (hp : (τ.map Complex.im).PosDef) (p q : Fin g → ℝ) (c t : ℂ)
    {z : Fin g → ℂ} (hz : z = (fun i => (p i : ℂ)) + τ.mulVec (fun i => (q i : ℂ))) :
    ‖c * (cexp (Real.pi / 2 * (z ⬝ᵥ (CanTh.imInv τ).mulVec z)) * t)‖ ^ 2 *
        Real.exp (-Real.pi * (hermForm (CanTh.imInv τ) z z).re) =
      ‖c‖ ^ 2 * (‖t‖ ^ 2 * Real.exp (-2 * Real.pi * (q ⬝ᵥ (τ.map Complex.im).mulVec q))) := by sorry
