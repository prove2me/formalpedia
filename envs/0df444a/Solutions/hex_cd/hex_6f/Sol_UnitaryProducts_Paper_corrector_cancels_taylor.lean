-- Prove2me | solution 1 for UnitaryProducts.Paper.corrector_cancels_taylor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:25:38.007509+00:00
-- url     : https://prove2.me/submissions/f29410f7-2d7e-4909-b050-909dcba59ca6

module
public import Definitions.hex_01.hex_04.Def_UnitaryProducts_Corrector_SeparatedFrameBounds
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts UnitaryProducts.Paper
open Complex
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution (K G Y Yd D : 𝕄) (τ : ℝ)
    (heq : Yd + I • (G * Y - Y * G) = τ • D) :
    K - G - Yd - I • (K * Y - Y * G) =
      K - G - τ • D - I • ((K - G) * Y) := by
  rw [← heq]
  simp only [smul_sub, sub_mul, sub_sub]
  abel
end UnitaryProducts.Paper
