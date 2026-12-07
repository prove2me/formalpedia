-- Prove2me | Theorems.hex_2b.hex_b7.Thm_LawsOfForm_iterant_spacetime
-- name    : LawsOfForm.iterant_spacetime
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-12-07T05:57:28.068006+00:00
-- url     : https://prove2.me/theorems/2bb72b3d-06f3-57e5-8db5-96e61c9d8d7f
-- title:
--   Kauffman's iterants — The polarity and the Lorentz transformation
-- statement:
--   Iterants [a, b] over a commutative ring combine componentwise. The polarity σ = [-1, 1] has σσ = 1; the event [t - x, t + x] is t + xσ; the product of its two components is the interval t² - x²; and an iterant [k, k⁻¹] with k a unit preserves that product, as the Lorentz transformation does.
-- source:
--   L. H. Kauffman, 'Space and Time in Computation and Discrete Physics' (2010), section 5.

import Definitions.hex_c9.hex_53.Def_LawsOfForm_Iterants
import Mathlib.Algebra.Group.Units.Basic

set_option autoImplicit false

namespace LawsOfForm
theorem iterant_spacetime {R : Type} [CommRing R] :
    polarity R * polarity R = 1 ∧
    (∀ t x : R, ((t - x, t + x) : R × R) = (t, t) + (x, x) * polarity R) ∧
    (∀ t x : R, (t - x) * (t + x) = t * t - x * x) ∧
    (∀ (k : Rˣ) (p : R × R),
      (((k : R), ((k⁻¹ : Rˣ) : R)) * p).1 * (((k : R), ((k⁻¹ : Rˣ) : R)) * p).2 = p.1 * p.2) := by sorry
end LawsOfForm
