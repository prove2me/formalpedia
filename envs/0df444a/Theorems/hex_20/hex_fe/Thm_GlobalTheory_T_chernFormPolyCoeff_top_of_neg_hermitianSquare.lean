-- Prove2me | Theorems.hex_20.hex_fe.Thm_GlobalTheory_T_chernFormPolyCoeff_top_of_neg_hermitianSquare
-- name    : GlobalTheory.T.chernFormPolyCoeff_top_of_neg_hermitianSquare
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:02:58.567223+00:00
-- url     : https://prove2.me/theorems/20fe71f9-9076-55f4-9c48-626779a936b0
-- title:
--   T: chern Form Poly Coeff top of neg hermitian Square
-- statement:
--   The T construction uses the chern Form Poly Coeff top of neg hermitian Square property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernFormPolyCoeffTopOfNegHermitianSquareStatement.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernFormPolyCoeffTopOfNegHermitianSquareStatement.lean#L10-L13

import Mathlib
import Definitions.hex_6e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernFormPolyCoeffTopOfNegHermitianSquare
import Mathlib
import Definitions.hex_8c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegSqZero
import Definitions.hex_10.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernFormPolyCoeffTopOfNegHermitianSquareStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MvPolynomial GlobalTheory.GoodMetric GlobalTheory.HermFrame GlobalTheory.PointFormSign
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ComplexOrder Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.chernFormPolyCoeff_top_of_neg_hermitianSquare : ∀ {n m r : ℕ} (G : V n → Matrix (Fin m) (Fin m) ℂ) (v : V n) (S : Matrix (Fin m) (Fin m) ℂ)
    (T : V n →ₗ[ℂ] Matrix (Fin m) (Fin r) ℂ), IsUnit S.det →
    (∀ ξ η, curv G v ξ η = S⁻¹ * (-(T ξ * (T η)ᴴ)) * S) → chernPoly G v m = (-1) ^ m * (sqPoly T).det := by sorry
