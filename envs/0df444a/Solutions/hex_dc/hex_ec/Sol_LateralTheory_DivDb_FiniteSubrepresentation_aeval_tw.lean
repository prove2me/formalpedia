-- Prove2me | solution 1 for LateralTheory.DivDb.FiniteSubrepresentation.aeval_tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:53:02.575276+00:00
-- url     : https://prove2.me/submissions/caf2f491-34e2-4df5-98d6-d74f2f65a882

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_25.hex_64.Def_Development_EtaleCohomology_DivisorCycles_FinSubOf
import Theorems.hex_2a.hex_30.Thm_LateralTheory_DivDb_FiniteSubrepresentation_pow_tw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.FiniteSubrepresentation
variable {K : Type} [Field K] {N n : ℕ}
namespace LateralTheory.DivDb.FiniteSubrepresentation
theorem _root_.solution (X : Matrix (Fin N) (Fin N) K) (Y : Matrix (Fin n) (Fin n) K) (T : Matrix (Fin N) (Fin n) K)
    (h : X * T = T * Y) (q : Polynomial K) : Polynomial.aeval X q * T = T * Polynomial.aeval Y q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, hp, hq]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, Matrix.smul_mul,
      Matrix.mul_smul, pow_tw X Y T h]
end LateralTheory.DivDb.FiniteSubrepresentation
