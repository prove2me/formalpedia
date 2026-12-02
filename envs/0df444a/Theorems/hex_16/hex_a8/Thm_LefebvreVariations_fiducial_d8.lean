-- Prove2me | Theorems.hex_16.hex_a8.Thm_LefebvreVariations_fiducial_d8
-- name    : LefebvreVariations.fiducial_d8
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:16:05.71584+00:00
-- url     : https://prove2.me/theorems/16a853a6-aa37-4461-a38b-720c9dd0665c
-- title:
--   Lefebvre's variations, No. 282 — on a theme by Zauner: a Weyl-Heisenberg fiducial vector exists in dimension 8
-- statement:
--   There is a unit vector $\psi\in\mathbb{C}^{8}$, indexed by $\mathbb{Z}/8$, such that for every pair $(a,b)\ne(0,0)$ in $(\mathbb{Z}/8)^2$
--   $$
--   \Bigl|\sum_{x\in\mathbb{Z}/8}\overline{\psi(x)}\,\omega^{bx}\,\psi(x+a)\Bigr|^2 \;=\; \frac{1}{9}, \qquad \omega=e^{2\pi i/8}.
--   $$
--
--   Such a Weyl-Heisenberg fiducial vector produces, by acting with the $d^2=64$ displacement operators, a symmetric informationally complete POVM (a SIC) in dimension $8$; this is the case $d=8$ of Zauner's conjecture, which asserts the existence for every $d$. The case is known to hold (exact fiducials are known); the statement here is only its existence.
--
--   **Formalization Note** The statement has the same form as the platform's `WeylHeisenbergSIC.fiducial_exists_conjecture_c5ea` with $d=8$: a function `ψ : ZMod 8 → ℂ` with `∑ x, Complex.normSq (ψ x) = 1` and, for all `a b : ZMod 8` with `(a,b) ≠ (0,0)`, `Complex.normSq (∑ x, star (ψ x) * (ZMod.stdAddChar (b*x) * ψ (x+a))) = (((8 : ℕ) : ℝ) + 1)⁻¹`.
--
--   **Why this is a variation.** Variation on the open mission 'Zauner's Conjecture (SIC-POVMs)' (WeylHeisenbergSIC.fiducial_d_ge_3 and its companions). It is the case d = 8, stated with the parent's own Weyl-Heisenberg formulation, a finite explicit instance where the fiducial is a concrete vector of C^8 satisfying 63 algebraic equations; it continues the cases d = 3..6.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   Scott and Grassl, SIC-POVMs: a new computer study, J. Math. Phys. 51 (2010) 042203 (exact fiducials for the Weyl-Heisenberg group in every dimension d <= 67; cited from memory), and Zauner's thesis (Vienna, 1999). Truth check: the author found a fiducial numerically for the exact convention of the statement (nonlinear least squares on the 63 conditions, residual 3e-16 in dimension 8). Origin: the open mission 'Zauner's Conjecture (SIC-POVMs)' (platform theorems WeylHeisenbergSIC.fiducial_d_ge_2 and fiducial_d_ge_3).

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace LefebvreVariations

/-- Zauner's conjecture in dimension 8, Weyl-Heisenberg form: a fiducial vector in `ℂ^8`. -/
theorem fiducial_d8 :
    ∃ ψ : ZMod 8 → ℂ,
      (∑ x : ZMod 8, Complex.normSq (ψ x)) = 1 ∧
      ∀ a b : ZMod 8, (a,b) ≠ (0,0) →
        Complex.normSq (∑ x : ZMod 8, star (ψ x) *
          (ZMod.stdAddChar (b*x) * ψ (x+a))) = (((8 : ℕ) : ℝ) + 1)⁻¹ := by
  sorry

end LefebvreVariations
