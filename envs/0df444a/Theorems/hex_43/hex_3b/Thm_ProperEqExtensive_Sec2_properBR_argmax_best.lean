-- Prove2me | Theorems.hex_43.hex_3b.Thm_ProperEqExtensive_Sec2_properBR_argmax_best
-- name    : ProperEqExtensive.Sec2.properBR_argmax_best
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:16:55.999342+00:00
-- url     : https://prove2.me/theorems/433b66b5-0aa7-5669-9fc3-57f4adbd1085
-- title:
--   The most likely strategy of an $\varepsilon$-proper best response ($\varepsilon<1$) is a best response
-- statement:
--   Let $G$ be a finite normal-form game, $i$ a player, and $\pi$ a mixed profile in which $\pi_i$ is an $\varepsilon$-proper best response with $\varepsilon<1$ (Definition 2.4): $\pi_i$ is fully mixed, and $u_i(a,\pi_{-i})<u_i(b,\pi_{-i})$ implies $\pi_i(a)\le\varepsilon\,\pi_i(b)$. If $a\in S_i$ is a most likely pure strategy, meaning $\pi_i(b)\le\pi_i(a)$ for all $b\in S_i$, then $a$ is a best pure response to $\pi_{-i}$:
--
--   $$u_i(b,\pi_{-i})\le u_i(a,\pi_{-i})\qquad\text{for every }b\in S_i .$$
--
--   Since $\varepsilon<1$, a proper best response ranks pure strategies consistently with their payoffs: a strictly better strategy has strictly larger probability. In particular, the mode of an $\varepsilon$-proper best response can be read off as an exact best response. Proper-equilibrium computations use this to extract best responses from symbolic or approximate $\varepsilon$-proper profiles.
--
--   **Formalization Note** $u_i(a,\pi_{-i})$ is `NFGame.devUtil i a π`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Definition 2.4, p. 5 (PDF p. 7).

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem properBR_argmax_best {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (ε : ℝ) (hε : ε < 1) (i : ι) (π : ∀ j, S j → ℝ)
    (hπ : G.IsEpsProperBR ε i π) (a : S i) (ha : ∀ b, π i b ≤ π i a) :
    ∀ b, G.devUtil i b π ≤ G.devUtil i a π := by sorry

end ProperEqExtensive.Sec2
