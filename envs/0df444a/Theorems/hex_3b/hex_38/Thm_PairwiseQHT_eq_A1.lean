-- Prove2me | Theorems.hex_3b.hex_38.Thm_PairwiseQHT_eq_A1
-- name    : PairwiseQHT.eq_A1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:28:28.971353+00:00
-- url     : https://prove2.me/theorems/3b38e223-8911-5f3c-8e81-7d0f7ab5a307
-- title:
--   Eq. (A1) — Ω_Y^{-1} = 2∫₀^∞ e^{−tY}(·)e^{−tY}dt is positive preserving for Y > 0
-- statement:
--   Let $Y>0$ be a positive definite operator on a finite-dimensional complex Hilbert space and $\Omega_Y=(L_Y+R_Y)/2$. Then for every operator $Z$ the map $t\mapsto e^{-tY}Ze^{-tY}$ is integrable on $(0,\infty)$ and
--   $$\Omega_Y^{-1}(Z)=2\int_0^\infty e^{-tY}Ze^{-tY}\,dt;$$
--   in particular $\Omega_Y^{-1}$ is positive preserving: $Z\ge0\Rightarrow\Omega_Y^{-1}(Z)\ge0$.
--
--   Differences from the source:
--   - reading: Ω_Y^{-1} for the Y of Proposition 2's proof (eigenvalues y_j > 0) → Y ≥ 0 and invertible (IsUnit Y); reason: Ω_Y^{-1} and the integral exist only for Y > 0, the case of the appendix; for singular Y positivity fails (Y = diag(1, 0), Z = all-ones 2×2: the Moore–Penrose value is [[1, 2], [2, 0]], not positive)
--   - reading: operators (finite eigen-expansion in (A1)) → a finite-dimensional complex Hilbert space; reason: the expansion (A1) is over finite eigenbases
--   - encoding: Ω_Y^{-1} → pinv (omega Y), the Moore–Penrose inverse, which is Ω_Y^{-1} since Ω_Y is invertible for Y > 0; reason: same operator
--   - encoding: ∫_0^∞ … dt → Bochner integral over Set.Ioi 0 together with its integrability; reason: Lean's integral is 0 for a non-integrable integrand; stating integrability makes the identity non-vacuous
-- source:
--   Kuan-Yi Lee, Ludovico Lami, Sharp pairwise reduction for quantum hypothesis testing, arXiv:2609.28440v1, Eq. (A1) (Appendix A, inverse of Omega_Y is positive preserving), p. 7

import Mathlib
import Definitions.hex_ac.hex_c0.Def_PairwiseQHT_Superop

open MeasureTheory
open scoped ComplexOrder

namespace PairwiseQHT

/-- Lee–Lami, arXiv:2609.28440v1, Eq. (A1) (Appendix A), p. 7: for `Y > 0` on a
finite-dimensional complex Hilbert space, `Ω_Y^{-1}(Z) = 2∫_0^∞ e^{−tY} Z e^{−tY} dt` for every
operator `Z` (the integrand is integrable), and `Ω_Y^{-1}` is positive preserving. -/
theorem eq_A1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [FiniteDimensional ℂ H] (Y : H →L[ℂ] H) (hY : 0 ≤ Y) (hYinv : IsUnit Y) :
    (∀ Z : H →L[ℂ] H,
      IntegrableOn (fun t : ℝ => NormedSpace.exp ((-(t : ℂ)) • Y) * Z *
        NormedSpace.exp ((-(t : ℂ)) • Y)) (Set.Ioi 0) ∧
      pinv (omega Y) Z = (2 : ℂ) • ∫ t in Set.Ioi (0 : ℝ),
        NormedSpace.exp ((-(t : ℂ)) • Y) * Z * NormedSpace.exp ((-(t : ℂ)) • Y)) ∧
    (∀ Z : H →L[ℂ] H, 0 ≤ Z → 0 ≤ pinv (omega Y) Z) := by sorry
