-- Prove2me | Theorems.hex_24.hex_f0.Thm_WeakCosmicCensorship_development_normal_sign
-- name    : WeakCosmicCensorship.development_normal_sign
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T11:22:31.362127+00:00
-- url     : https://prove2.me/theorems/24f08e35-fce4-5907-9822-e18059c09397
-- title:
--   Flipping the unit normal reverses the second fundamental form but keeps the slice
-- statement:
--   A development of initial data carries the unit normal to the slice only through an existential: some field $n$ is unit timelike, orthogonal to the slice, and reproduces the prescribed $h$ and $k$ through the induced metric and the second fundamental form.  Replacing $n$ by $-n$ keeps it unit timelike — the ambient inner product is even, so $\langle -n, -n\rangle = \langle n, n\rangle = -1$ — and keeps it orthogonal to the slice, while the second fundamental form, being linear in the normal, changes sign.  Hence the pointwise existential determines $k$ only up to a pointwise sign, and a constraint statement phrased over such a development cannot recover $k$.  The two positive clauses are preserved and the second fundamental form is reversed; this is the reason the smooth development carries the normal as a field.
-- source:
--   R. M. Wald, General Relativity (1984), Appendix B; chart calculus of the development

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

theorem development_normal_sign (g : MetricField) (ι : Coords3 → Coords) (n : Coords3 → Coords)
    (hunit : ∀ x : Coords3, gip g (ι x) (n x) (n x) = -1)
    (horth : ∀ x : Coords3, ∀ b : Fin 3,
      ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * n x A * jac34 ι x B b = 0) :
    (∀ x : Coords3, gip g (ι x) (- n x) (- n x) = -1) ∧
    (∀ x : Coords3, ∀ b : Fin 3,
      ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * (- n x) A * jac34 ι x B b = 0) ∧
    (∀ x : Coords3, ∀ a b : Fin 3,
      secondFundForm g ι (fun y => - n y) x a b = - secondFundForm g ι n x a b) := by
  sorry

end WeakCosmicCensorship
