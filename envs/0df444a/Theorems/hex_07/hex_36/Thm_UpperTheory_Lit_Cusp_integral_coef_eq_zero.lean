-- Prove2me | Theorems.hex_07.hex_36.Thm_UpperTheory_Lit_Cusp_integral_coef_eq_zero
-- name    : UpperTheory.Lit.Cusp.integral_coef_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:28:01.314926+00:00
-- url     : https://prove2.me/theorems/0736adbf-77ed-5261-ab9b-72f5e02c8d29
-- title:
--   Cusp: integral coef eq zero
-- statement:
--   The Cusp construction uses the integral coef eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/IntegralCoefEqZero.lean#L14-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/IntegralCoefEqZero.lean#L14-L63

import Mathlib
import Definitions.hex_0f.hex_e8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_DecaysZero
import Definitions.hex_b9.hex_88.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_Abstract
import Definitions.hex_2a.hex_4d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_ConvCoef
import Definitions.hex_e4.hex_34.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_ContinuousAverage
import Definitions.hex_c1.hex_e1.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_InvMemFlagN
import Definitions.hex_83.hex_f9.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_FlagNW
import Definitions.hex_9c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SchurOrthogonalityIndefiniteUnitaryGroupStatement
import Definitions.hex_c6.hex_7f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_IntegralCoefEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.FlagMeas GlobalTheory.RealInd UpperTheory.Lit.Cusp
open GlobalTheory.Dec (IsHaarSub IsIsoC NW IsSqIntIrr)
open scoped Topology InnerProductSpace

theorem UpperTheory.Lit.Cusp.integral_coef_eq_zero :
    ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsSqIntIrr ε σ → ∀ v a : H,
        Decays (coefOn (ε := ε) σ v v) → Decays (coefOn (ε := ε) σ a v) →
        ∀ W, IsIsoC ε W → ∀ ν : Measure (UJ ε), IsHaarSub (NW ε W) ν → ∀ x y : UJ ε,
          ∫ m, ⟪v, σ (umat (x * m * y)) a⟫_ℂ ∂ν = 0 := by sorry
