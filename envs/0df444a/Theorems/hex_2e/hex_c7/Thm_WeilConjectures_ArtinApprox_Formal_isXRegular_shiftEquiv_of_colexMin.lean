-- Prove2me | Theorems.hex_2e.hex_c7.Thm_WeilConjectures_ArtinApprox_Formal_isXRegular_shiftEquiv_of_colexMin
-- name    : WeilConjectures.ArtinApprox.Formal.isXRegular_shiftEquiv_of_colexMin
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:13:59.967915+00:00
-- url     : https://prove2.me/theorems/2ec79b9f-7d41-560b-955f-e78c6a23378d
-- title:
--   A change of variables making a series $x_0$-regular
-- statement:
--   Let $g\in R[[x_0,\dots,x_n]]$, $\alpha$ an exponent with nonzero coefficient that is minimal for the colexicographic order among exponents with nonzero coefficient, and $M>\alpha_i$ for all $i$. After $x_k\mapsto x_k+x_0^{M^{k}}$ ($k=1,\dots,n$), $g$ is $x_0$-regular of order $\sum_iM^i\alpha_i$.
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Lemma 5.12 and its proof, (5.13)–(5.19), pp. 48–49 (Numdam PDF pp. 27–28). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_af.hex_1b.Def_WeilConjectures_ArtinApprox_FormalRegular

open WeilConjectures WeilConjectures.ArtinApprox
open WeilConjectures.ArtinApprox.Formal
open MvPowerSeries
universe u v
variable {R : Type v} [CommRing R] {n : ℕ}

theorem WeilConjectures.ArtinApprox.Formal.isXRegular_shiftEquiv_of_colexMin {g : MvPowerSeries (Fin (n + 1)) R}
    {α : Fin (n + 1) →₀ ℕ} (hα : coeff α g ≠ 0)
    (hmin : ∀ d : Fin (n + 1) →₀ ℕ, coeff d g ≠ 0 →
      ¬ ∃ j, (∀ i, j < i → d i = α i) ∧ d j < α j)
    {M : ℕ} (hM : ∀ i, α i < M) :
    IsXRegular (shiftEquiv (fun k : Fin n ↦ M ^ ((k : ℕ) + 1))
      (fun _ ↦ pow_ne_zero _ (lt_of_le_of_lt (Nat.zero_le _) (hM 0)).ne') g)
      (∑ i : Fin (n + 1), M ^ (i : ℕ) * α i) := by sorry
