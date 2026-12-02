-- Prove2me | solution 1 for UnitaryProducts.neg_mulR_pow_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:15:45.983734+00:00
-- url     : https://prove2.me/submissions/12de2c3d-e90a-46a5-8868-fb5cd5b30ee1

module
public import Definitions.hex_41.hex_95.Def_UnitaryProducts_Corrector_ExponentialAverage
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_72.hex_7e.Def_UnitaryProducts_Corrector_Commutator
public import Theorems.hex_21.hex_60.Thm_UnitaryProducts_mulR_apply

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution (X : 𝕄) (n : ℕ) :
    ∀ E : 𝕄, ((-(mulR X)) ^ n) E = (-1 : ℂ) ^ n • (E * X ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro E
    rw [pow_succ, ContinuousLinearMap.mul_apply, ContinuousLinearMap.neg_apply, mulR_apply,
      ih (-(E * X)), pow_succ ((-1 : ℂ)), pow_succ' X, neg_mul, mul_assoc, smul_neg, ← neg_smul,
      mul_comm ((-1 : ℂ) ^ n) (-1 : ℂ), neg_one_mul]
end UnitaryProducts
