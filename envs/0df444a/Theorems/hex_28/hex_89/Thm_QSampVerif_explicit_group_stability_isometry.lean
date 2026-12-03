-- Prove2me | Theorems.hex_28.hex_89.Thm_QSampVerif_explicit_group_stability_isometry
-- name    : QSampVerif.explicit_group_stability_isometry
-- status  : Proved
-- author  : @ethanlee515
-- created : 2026-12-02T20:59:22.085365+00:00
-- url     : https://prove2.me/theorems/28899396-6d52-509a-b553-b071137463c0
-- title:
--   Explicit group stability isometry and exact error identity
-- statement:
--   For any family of unitaries indexed by a finite group, the explicit two-register Gowers–Hatami dilation is an isometry. For every group element and input density, its squared error in intertwining the original operators with the left regular representation is exactly the uniform average of the corresponding multiplication errors. The squared error has no square-root loss.
-- source:
--   Holler and Natarajan, arXiv:2609.38060, Definition 3.17 and Theorem 3.1 in the regular-representation basis. Section 12 of Chung, Cojocaru, Lee, and Lin uses this compiled self-test.

import Definitions.hex_b8.hex_61.Def_QSampVerif_refMass
import Mathlib.LinearAlgebra.Matrix.Permutation

set_option autoImplicit false

namespace QSampVerif

open scoped Matrix

theorem explicit_group_stability_isometry {G A : Type*} [Group G] [Fintype G] [Fintype A]
    [DecidableEq G] [DecidableEq A] (f : G → Matrix A A ℂ) (hf : ∀ h, (f h)ᴴ * f h = 1)
    (g : G) (ρ : Matrix A A ℂ) :
    let V : Matrix ((G × G) × A) A ℂ :=
      Matrix.of fun p a => ((Fintype.card G : ℝ)⁻¹ • f (p.1.2 * p.1.1⁻¹)) p.2 a
    let shifted := V.submatrix (fun p : (G × G) × A => ((g⁻¹ * p.1.1, p.1.2), p.2)) id
    Vᴴ * V = 1 ∧
      refMass ρ (V * f g - shifted) =
        (Fintype.card G : ℝ)⁻¹ * ∑ h, refMass ρ (f h * f g - f (h * g)) := by sorry

end QSampVerif
