-- Prove2me | Theorems.hex_1e.hex_62.Thm_FiniteEnergyPlane_exists_contDiff_comp_ccwLoop_eq
-- name    : FiniteEnergyPlane.exists_contDiff_comp_ccwLoop_eq
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T06:39:38.495252+00:00
-- url     : https://prove2.me/theorems/1e62377a-e1c5-557b-8b95-f3a0f12d4653
-- title:
--   A smooth periodic loop is the restriction of a smooth map of the plane to the unit circle
-- statement:
--   Let $F$ be a real normed space and $\mu:\mathbb R\to F$ smooth with $\mu(t+1)=\mu(t)$. Then there is a smooth $h:\mathbb C\to F$ with $h(e^{2\pi it})=\mu(t)$ for all $t$.
--
--   Role: extends boundary data given as periodic loops to the plane. Used for graph charts around punctured disks in the setting of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999).
--
--   **Formalization Note**: $e^{2\pi it}$ is `ccwLoop 1 t` from the definition file `FiniteEnergyPlane_Setting`; smoothness is over $\mathbb R$.
-- source:
--   Standard (extension of smooth functions)

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Every smooth `1`-periodic map `μ : ℝ → F` into a real normed space has the form
`μ t = h (e^{2πit})` for a smooth `h : ℂ → F`. -/
theorem exists_contDiff_comp_ccwLoop_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : ℝ → F) (hμ : ContDiff ℝ ∞ μ) (hper : Function.Periodic μ 1) :
    ∃ h : ℂ → F, ContDiff ℝ ∞ h ∧ ∀ t : ℝ, h (ccwLoop 1 t) = μ t := by
  sorry

end FiniteEnergyPlane
