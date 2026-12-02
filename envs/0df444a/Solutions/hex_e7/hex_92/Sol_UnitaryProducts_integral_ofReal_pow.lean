-- Prove2me | solution 1 for UnitaryProducts.integral_ofReal_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:16:13.244316+00:00
-- url     : https://prove2.me/submissions/7eeb905b-0817-481f-987d-6066b11251e6

module
public import Definitions.hex_41.hex_95.Def_UnitaryProducts_Corrector_ExponentialAverage
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_72.hex_7e.Def_UnitaryProducts_Corrector_Commutator

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution (m : ℕ) :
    (∫ τ in (0 : ℝ)..1, (τ : ℂ) ^ m) = ((m : ℂ) + 1)⁻¹ := by
  simp_rw [← Complex.ofReal_pow, intervalIntegral.integral_ofReal, integral_pow]
  norm_num
end UnitaryProducts
