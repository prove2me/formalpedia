-- Prove2me | Theorems.hex_45.hex_dc.Thm_Sublemma_MO_mo_152588
-- name    : Sublemma.MO.mo_152588
-- status  : Open
-- author  : @1-13rm0d
-- created : 2026-12-16T19:43:59.009881+00:00
-- url     : https://prove2.me/theorems/45dc65b5-dc6e-5f09-8660-50da3bc5aa1c
-- title:
--   The nonintegral j-invariant of X₀(11)
-- statement:
--   For the rational Weierstrass model $y^2+y=x^3-x^2-10x-20$, show that $c_4=496$, $\Delta=-161051$ and $c_4^3/\Delta=-122023936/161051$ is not an integer.
-- source:
--   https://mathoverflow.net/questions/152588

import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Tactic.NormNum

set_option autoImplicit false

def X0_11 : WeierstrassCurve ℚ := ⟨0, -1, 1, -10, -20⟩

namespace Sublemma.MO
theorem mo_152588 : X0_11.c₄ = 496 ∧ X0_11.Δ = -161051 ∧
    X0_11.c₄ ^ 3 / X0_11.Δ = -122023936 / 161051 ∧
    ¬ ∃ n : ℤ, X0_11.c₄ ^ 3 / X0_11.Δ = (n : ℚ) := by sorry
end Sublemma.MO
