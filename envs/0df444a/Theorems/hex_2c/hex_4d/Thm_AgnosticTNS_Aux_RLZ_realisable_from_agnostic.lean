-- Prove2me | Theorems.hex_2c.hex_4d.Thm_AgnosticTNS_Aux_RLZ_realisable_from_agnostic
-- name    : AgnosticTNS.Aux.RLZ.realisable_from_agnostic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:07:08.901237+00:00
-- url     : https://prove2.me/theorems/2c4da0f0-56cc-59c1-9721-6a1b491393fa
-- title:
--   Realisable inputs: $\mathrm{OPT}=1$ and agnostic error $\epsilon^2/4$ gives trace error $\epsilon$
-- statement:
--   This is the reduction from realisable to agnostic tomography in the Discussion (Section 6.6, Eq. (6.58)).
--
--   Let $G=([n],E)$ be a graph, $\chi\in\mathbb N$, and let $|\psi\rangle\in\mathcal S_d(G,\chi)$ be a tensor network state, with $\rho=|\psi\rangle\langle\psi|$. Then
--
--   $$
--   \mathrm{OPT}_{G,\chi}(\rho)=\sup_{|\phi\rangle\in\mathcal S_d(G,\chi)}\langle\phi|\rho|\phi\rangle=1 .
--   $$
--
--   Moreover, let $\epsilon\ge0$ and let $|\hat\psi\rangle$ be any unit vector meeting the agnostic guarantee with additive error $\epsilon^2/4$, i.e. $\langle\hat\psi|\rho|\hat\psi\rangle\ge\mathrm{OPT}_{G,\chi}(\rho)-\epsilon^2/4$. Then
--
--   $$
--   \bigl\|\,|\hat\psi\rangle\langle\hat\psi|-|\psi\rangle\langle\psi|\,\bigr\|_1\le\epsilon .
--   $$
--
--   Thus every agnostic learner yields a trace-norm reconstruction guarantee on the reference class, with polynomial overhead in the accuracy parameter.
--
--   **Formalization Note** $|\psi\rangle\langle\psi|$ is `vecMulVec ψ (star ψ)`, $\langle\phi|\rho|\phi\rangle$ is `expVal`, and $\|\cdot\|_1$ is `WildeQIT.traceNorm`. Only the upper bound of the pure-state identity (3.3) is needed.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Section 6.6 (Discussion), Eq. (6.58) with Eq. (3.3), p.61

import Mathlib
import Definitions.hex_85.hex_27.Def_AgnosticTNS_OPT
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
open Matrix
open AgnosticTNS

namespace AgnosticTNS.Aux.RLZ

theorem realisable_from_agnostic {n d χ : ℕ} (G : SimpleGraph (Fin n)) (ψ : (Fin n → Fin d) → ℂ)
    (hψ : ψ ∈ TNSchi d G χ) (ψhat : (Fin n → Fin d) → ℂ) (hψhat : ∑ x, ‖ψhat x‖ ^ 2 = 1)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hov : OPT d G χ (vecMulVec ψ (star ψ)) - ε ^ 2 / 4 ≤ expVal (vecMulVec ψ (star ψ)) ψhat) :
    OPT d G χ (vecMulVec ψ (star ψ)) = 1 ∧
      WildeQIT.traceNorm (vecMulVec ψhat (star ψhat) - vecMulVec ψ (star ψ)) ≤ ε := by sorry

end AgnosticTNS.Aux.RLZ
