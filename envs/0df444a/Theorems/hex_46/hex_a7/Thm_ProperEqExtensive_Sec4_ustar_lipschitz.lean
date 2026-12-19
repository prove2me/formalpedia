-- Prove2me | Theorems.hex_46.hex_a7.Thm_ProperEqExtensive_Sec4_ustar_lipschitz
-- name    : ProperEqExtensive.Sec4.ustar_lipschitz
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:01:17.723988+00:00
-- url     : https://prove2.me/theorems/46a72316-a4ad-57f0-a1f5-f6bbb5944edf
-- title:
--   LP (3) value $u^\ast(\sigma)$ is $1$-Lipschitz in $u$ for $\ell_1$
-- statement:
--   Let $X\subset\mathbb R^{\Sigma}$ be the sequence-form polytope of a tree-form decision problem, and for a utility vector $u$ and a sequence $\sigma$ let
--
--   $$u^\ast(\sigma)=\max\{\langle x,u\rangle : x\in X,\ x[\sigma]=1\}$$
--
--   be the value of LP (3). Then $u^\ast(\sigma)$ is $1$-Lipschitz in $u$ with respect to the $\ell_1$ norm: for all utility vectors $u,v$,
--
--   $$|u^\ast(\sigma)-v^\ast(\sigma)|\le\sum_{k\in\Sigma}|u[k]-v[k]|=\|u-v\|_1 .$$
--
--   In the paper, the utility vectors $u_i(\cdot,x_{-i})$ depend continuously on the opponents' strategies. This lemma transfers that continuity to the LP (3) values $u_i^\ast(\sigma)$, which define $\varepsilon$-sequentially proper best responses (Section 4). Strict inequalities $u^\ast(\sigma)<u^\ast(\sigma')$ are therefore stable under small perturbations of the profile, which is what limit arguments for sequentially proper equilibria rely on.
--
--   **Formalization Note** $u^\ast(\sigma)$ is `TFDP.ustar u σ`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 4, p. 9 (PDF p. 11): LP (3).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem ustar_lipschitz (T : TFDP) (u v : Fin T.m → ℝ) (σ : Fin T.m) :
    |T.ustar u σ - T.ustar v σ| ≤ ∑ k, |u k - v k| := by sorry

end ProperEqExtensive.Sec4
