-- Prove2me | Theorems.hex_26.hex_71.Thm_Kyprianou_Ch05_jumpTruncatedDifferenceBound
-- name    : Kyprianou.Ch05.jumpTruncatedDifferenceBound
-- status  : Proved
-- author  : @Jonats Zerep
-- created : 2026-11-27T09:25:39.468879+00:00
-- url     : https://prove2.me/theorems/267141c0-a3f5-4b04-a734-2ca7ba9f2074
-- title:
--   Theorem 5.7 (stability, Tonelli core): unscaled truncated jump difference bounded by eta times tail mass
-- statement:
--   Under the hypotheses of Kyprianou Theorem 5.7, if two bounded continuous tests $f,g$ vanishing at $(0,0)$ differ uniformly by at most $\eta$, then at every level $x$ the unscaled window-truncated jump terms differ by at most $\eta$ times the total jump tail mass $\int_0^\infty \Pi((y,\infty))\,dy$. The proof is Tonelli: the difference of the integrals is at most the integral of the absolute difference, the inner integral is at most $\eta\,\Pi((y,\infty))$, and enlarging the window $[0,x]$ to $[0,\infty)$ only increases the bound.
-- source:
--   Kyprianou (2006), first edition, Theorem 5.7, printed p. 121.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch05
/-- Tonelli core of jump stability: the unscaled truncated jump terms of two
uniformly close tests differ by at most eta times the total tail mass. -/
theorem jumpTruncatedDifferenceBound
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (U : Real → Measure Real)
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hFiniteMean : Integrable (Y (1 : NNReal)) P)
    (hPositiveMean : 0 < ∫ omega, Y 1 omega ∂P)
    (hNonLattice : NonLatticeMeasure (U 0)) :
  ∀ f g : Real × Real → Real, IsBoundedContinuousTest f → IsBoundedContinuousTest g →
    f (0, 0) = 0 → g (0, 0) = 0 → ∀ η : Real, 0 < η →
    (∀ z : Real × Real, |f z - g z| ≤ η) → ∀ x : Real,
      |(∫ y in Set.Icc (0 : Real) x, ∫ z in Set.Ioi y, f (z - y, y) ∂Pi ∂volume) - (∫ y in Set.Icc (0 : Real) x, ∫ z in Set.Ioi y, g (z - y, y) ∂Pi ∂volume)| ≤ η * (∫ y in Set.Ici (0 : Real), (Pi (Set.Ioi y)).toReal ∂volume) := by
  sorry
end Kyprianou.Ch05
