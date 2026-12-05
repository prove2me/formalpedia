-- Prove2me | Theorems.hex_29.hex_25.Thm_WeilConjectures_ArtinApprox_mem_maximalIdeal_pow_of_toMvPowerSeries_mem
-- name    : WeilConjectures.ArtinApprox.mem_maximalIdeal_pow_of_toMvPowerSeries_mem
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:24.769789+00:00
-- url     : https://prove2.me/theorems/29256f1e-0fa8-5fc5-b977-05e248bab984
-- title:
--   $\iota(a)\in(x)^k$ implies $a\in\mathfrak m^k$
-- statement:
--   For a field $K$ and $n\in\mathbb N$, $K\langle x\rangle$ (Lean `AlgPS K n`) is the henselization of the pair $(K[x_1,\dots,x_n],(x_1,\dots,x_n))$, the ring of algebraic power series, and $\iota:K\langle x\rangle\to K[[x]]$ (Lean `toMvPowerSeries`) the canonical map. If $\iota(a)\in(x)^k$, then $a\in\mathfrak m_{K\langle x\rangle}^k$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.2 (tag 0AGU), p. 36. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_67.hex_11.Def_WeilConjectures_ArtinApprox_AlgPSUnivHeavy2
import Mathlib
import Definitions.hex_74.hex_fc.Def_WeilConjectures_ArtinApprox_AlgPS

open WeilConjectures
open WeilConjectures.ArtinApprox
set_option backward.isDefEq.respectTransparency false
open IsLocalRing MvPolynomial
open WeilConjectures.Etale WeilConjectures.Etale.Henselization
universe u
variable (K : Type u) [Field K] (n : ℕ)

theorem WeilConjectures.ArtinApprox.mem_maximalIdeal_pow_of_toMvPowerSeries_mem {k : ℕ} {a : AlgPS K n}
    (ha : toMvPowerSeries K n a ∈
      Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) K)) ^ k) :
    a ∈ maximalIdeal (AlgPS K n) ^ k := by sorry
