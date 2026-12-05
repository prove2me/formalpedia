-- Prove2me | Theorems.hex_1b.hex_a8.Thm_WeilConjectures_Homological_derivedPushCompositionNatIso_shiftCompat
-- name    : WeilConjectures.Homological.derivedPushCompositionNatIso_shiftCompat
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:33:49.449919+00:00
-- url     : https://prove2.me/theorems/1ba8829d-c6e2-5f98-a11c-def10f6cf54d
-- title:
--   The composition isomorphism of derived pushforwards is compatible with the shift step
-- statement:
--   For $f:X\to Y$ and $g:Y\to S$, the isomorphism $R(gf)_*\cong Rg_*\circ Rf_*$ (`derivedPushCompositionNatIso`) is compatible with the shift steps.
--   A *shift step* for a functor $F$ between derived categories (`ShiftStep F`) is a natural isomorphism $F(K[1])\cong F(K)[1]$; for right derived functors it is `rfShift`, and for a functor commuting with shifts it is `ShiftStep.ofCommShift`. A natural transformation $\tau:F\to G$ is *compatible* with steps $\sigma$, $\sigma'$ (`ShiftStep.Compat`) when $\sigma'\circ\tau_{K[1]}=\tau_K[1]\circ\sigma$ for all $K$ (`CompatAt` at one object). `singleRead σ n m` is the resulting identification $H^{n+m}F(A[-n])\cong H^mF(A[0])$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), p. 21, (2.1.1), pp. 38–39, and (2.2.7), pp. 45–46; Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.22.1 (tag 015M), p. 74, and Lemma 13.14.16 (tag 05T2), p. 53. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_91.hex_33.Def_WeilConjectures_Homological_ShiftStep_ShiftStep
import Definitions.hex_e3.hex_ce.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenNat

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (rfShift)

open WeilConjectures.PoincareDuality.TraceFK (derivedPushCompositionNatIso)
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Homological.derivedPushCompositionNatIso_shiftCompat {X Y S : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ S) :
    ShiftStep.Compat (rfShift (smallEtalePushforward (f ≫ g)))
      (ShiftStep.comp (rfShift (smallEtalePushforward f)) (rfShift (smallEtalePushforward g)))
      (derivedPushCompositionNatIso f g).hom := by sorry
