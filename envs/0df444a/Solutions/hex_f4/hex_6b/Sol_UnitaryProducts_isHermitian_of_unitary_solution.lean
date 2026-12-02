-- Prove2me | solution 1 for UnitaryProducts.isHermitian_of_unitary_solution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:08:51.754164+00:00
-- url     : https://prove2.me/submissions/53504058-05e0-4be4-bad0-55cc0b2e3202

module
public import Definitions.hex_5d.hex_23.Def_UnitaryProducts_Evolution_DysonSeries
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory NormedSpace
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {U : ℝ → 𝕄} {K : 𝕄} {t : ℝ}
    (hU : HasDerivAt U (-I • (K * U t)) t)
    (hu : ∀ᶠ s in nhds t, star (U s) * U s = 1) : K.IsHermitian := by
  have hright := mul_eq_one_comm.mp hu.self_of_nhds
  have hz := ((hU.star.mul hU).congr_of_eventuallyEq (hu.mono fun _ h ↦ h.symm)).unique
    (hasDerivAt_const t (1 : 𝕄))
  have he := congrArg (fun A : 𝕄 ↦ -I • (U t * A * star (U t))) hz
  simp only [Matrix.star_mul, StarModule.star_smul, star_neg,
    Complex.star_def, Complex.conj_I, neg_neg, mul_add, add_mul,
    smul_add, smul_mul_assoc, mul_smul_comm, ← mul_assoc, hright,
    one_mul, zero_mul, mul_zero, smul_zero] at he
  exact show star K = K from sub_eq_zero.mp (by simpa [mul_assoc, hright, smul_smul, sub_eq_add_neg] using he)
end UnitaryProducts
