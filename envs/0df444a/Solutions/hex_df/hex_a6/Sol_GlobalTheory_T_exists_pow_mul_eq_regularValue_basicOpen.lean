-- Prove2me | solution 1 for GlobalTheory.T.exists_pow_mul_eq_regularValue_basicOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:30:57.001945+00:00
-- url     : https://prove2.me/submissions/7a92fbd6-6c4e-4333-aa23-0c18580d627e

import Mathlib
import Definitions.hex_ad.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMulEqRegularValueBasicOpen
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_4e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMulEqRegularValueBasicOpenStatement
import Theorems.hex_5e.hex_c0.Thm_GlobalTheory_ClearDen_exists_pow_mul_eq_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Over (Sp ℂ)) [GrpObj A] (g : ℕ) (L : LB A.left) (u : HolUnif A L g), ∀ (U : A.left.Opens), IsAffineOpen U → ∀ (r : Γ(A.left, U)) (k : (Fin g → ℂ) → ℂ), IsReg u.ex (A.left.basicOpen r) k → ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∃ b : Γ(A.left, U), ∀ z ∈ pre u.ex (A.left.basicOpen r), val u.ex U b z = val u.ex U r z ^ N * k z := by
  first | exact @GlobalTheory.ClearDen.exists_pow_mul_eq_val | exact GlobalTheory.ClearDen.exists_pow_mul_eq_val | (intros; apply GlobalTheory.ClearDen.exists_pow_mul_eq_val <;> assumption)
end _root_.GlobalTheory.T
