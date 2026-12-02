-- Prove2me | solution 1 for Formalism.L2.AlgTh.RepresentativeBijection.sqrt_pow_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T14:48:43.165336+00:00
-- url     : https://prove2.me/submissions/fca3e599-03e1-43ae-88da-03d6454ce46c

import Definitions.hex_f3.hex_82.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementNorm
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormPow
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsReps IsSemiChar imgLat Th alphaQ qOf opU
  relIdx inter fixedBy stdH stdLat blk4 pow4 slice tens4 kernel4 sumU IsIsom F0 StdData prodFn)
open Formalism.L2.Th1.GD (LocNorm)
open Formalism.L2.AlgTh.RepresentativeBijection
namespace Formalism.L2.AlgTh.RepresentativeBijection
theorem _root_.solution (r k : ℕ) :
    ((Real.sqrt ((r ^ k : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ = (((Real.sqrt r : ℝ) : ℂ)⁻¹) ^ k := by
  have h : Real.sqrt ((r ^ k : ℕ) : ℝ) = Real.sqrt r ^ k := by
    conv_lhs => rw [Nat.cast_pow, ← Real.sq_sqrt (Nat.cast_nonneg r)]
    rw [← pow_mul, mul_comm 2 k, pow_mul, Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) _)]
  rw [h, Complex.ofReal_pow, inv_pow]
end Formalism.L2.AlgTh.RepresentativeBijection
