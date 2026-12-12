-- Prove2me | Theorems.hex_48.hex_4e.Thm_FiniteEnergyPlane_exists_pos_le_abs_sub_period
-- name    : FiniteEnergyPlane.exists_pos_le_abs_sub_period
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-12T17:09:20.99878+00:00
-- url     : https://prove2.me/theorems/484ef2b7-0e76-564f-a9f8-8b13ed34bf78
-- title:
--   Periods of nondegenerate Reeb orbits up to a bound are uniformly separated
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb R^{2n+2}$ be a strictly star-shaped level on which every periodic Reeb orbit of period at most $C$ is nondegenerate. Then there is $\gamma>0$ such that any two periodic Reeb orbits of period at most $C$ either have the same period or have periods differing by at least $\gamma$.
--
--   Role: the periods at most $C$ form a discrete set, so a period can be recovered exactly from an approximate value; used when comparing asymptotic ends of punctured curves.
--
--   **Formalization Note** Strict star-shapedness is `IsStrictlyStarShapedLevel`, orbits are `ReebOrbit H` (periods need not be minimal), nondegeneracy is `ReebOrbit.IsNondegenerate`. The conclusion is `∃ γ > 0, ∀ Q Q' : ReebOrbit H, Q.T ≤ C → Q'.T ≤ C → Q.T ≠ Q'.T → γ ≤ |Q.T - Q'.T|`.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory, Topics in Nonlinear Analysis (1999), Theorem 1.15 and Section 11

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

/-- Gap between periods. Let `H` be a strictly star-shaped level on which every periodic Reeb orbit
of period at most `C` is nondegenerate. Then there is `γ > 0` such that any two periodic Reeb orbits
of period at most `C` either have the same period or periods differing by at least `γ`. -/
theorem exists_pos_le_abs_sub_period {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (C : ℝ) (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate) :
    ∃ γ > 0, ∀ Q Q' : ReebOrbit H, Q.T ≤ C → Q'.T ≤ C → Q.T ≠ Q'.T → γ ≤ |Q.T - Q'.T| := by
  sorry

end FiniteEnergyPlane
