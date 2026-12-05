-- Prove2me | Theorems.hex_23.hex_e0.Thm_WeilConjectures_TraceFormula_LevelSystem_exists_eq_pow_smul_of_toLevel_eq_zero
-- name    : WeilConjectures.TraceFormula.LevelSystem.exists_eq_pow_smul_of_toLevel_eq_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-26T05:38:56.206489+00:00
-- url     : https://prove2.me/theorems/23e0e850-cd95-48b6-b64d-bdad743617a7
-- title:
--   For a strict $\ell$-adic system of matrix complexes with limit $C$: $\ker\big(H^i(C)\to H^i(C_\nu)\big)\subseteq\ell^{\nu+1}H^i(C)$
-- statement:
--   Let $\ell$ be a prime and $S=(C_\nu,\varphi_\nu)_{\nu\ge 0}$ a level system of ranks $r$ (see `WeilConjectures_TraceFormula_LevelSystem`): $C_\nu$ is a complex of free $\mathbb Z/\ell^{\nu+1}$-modules of ranks $r_i$ given by matrices, and $C_{\nu+1}$ reduces to $C_\nu$ modulo $\ell^{\nu+1}$. Let $C$ be the limit complex over $\mathbb Z_\ell$ and, for $\nu,i\ge 0$, let
--   $$\pi_\nu\colon H^i(C)\to H^i(C_\nu)$$
--   be the map induced by reduction modulo $\ell^{\nu+1}$.
--
--   Then every class killed by $\pi_\nu$ is divisible by $\ell^{\nu+1}$: if $h\in H^i(C)$ and $\pi_\nu(h)=0$, there is $w\in H^i(C)$ with
--   $$h=\ell^{\nu+1}\,w .$$
--
--   Equivalently, the map $H^i(C)/\ell^{\nu+1}H^i(C)\to H^i(C_\nu)$ induced by $\pi_\nu$ is injective. This controls the order of the finite-level components of a class in $H^i(C)$.
-- source:
--   Cohomology sequence of $0\to K\xrightarrow{\ell^{\nu+1}}K\to K/\ell^{\nu+1}K\to 0$ for a complex $K$ of free $\mathbb Z_\ell$-modules. For the complex $K$ and its reductions: P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, « Rapport sur la formule des traces », 4.11, pp. 96–97; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Ergebnisse der Mathematik (3) 13, Springer, 1988, Chapter II, §4, proof of Lemma 4.1, pp. 170–171. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_14.hex_04.Def_WeilConjectures_TraceFormula_LevelSystem
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex

open WeilConjectures
open Padic
open CategoryTheory AlgebraicGeometry TensorProduct
open WeilConjectures.Etale WeilConjectures.TraceFormula
variable (ℓ : ℕ) [Fact ℓ.Prime]
variable {ℓ}
open Matrix

theorem WeilConjectures.TraceFormula.LevelSystem.exists_eq_pow_smul_of_toLevel_eq_zero {r : ℕ → ℕ} (S : LevelSystem ℓ r) (ν i : ℕ) (h : S.Cz.H i)
    (hh : S.toLevel ν i h = 0) : ∃ w, h = ((ℓ : ℤ_[ℓ]) ^ (ν + 1)) • w := by sorry
