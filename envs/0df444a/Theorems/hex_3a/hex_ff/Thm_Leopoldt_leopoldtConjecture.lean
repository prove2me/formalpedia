-- Prove2me | Theorems.hex_3a.hex_ff.Thm_Leopoldt_leopoldtConjecture
-- name    : Leopoldt.leopoldtConjecture
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T13:51:20.518497+00:00
-- url     : https://prove2.me/theorems/3aff11f1-f30f-5784-b54e-1b7ac2027775
-- title:
--   Leopoldt's conjecture for every number field and every prime
-- statement:
--   For every prime $p$ and every number field $K$, Leopoldt's conjecture holds: the Leopoldt defect of $K$ at $p$ vanishes. There are no further hypotheses; $p = 2$ is included.
--
--   The defect is the platform's shared encoding (`Leopoldt.LeopoldtConjecture`, bundle `Def_LeopoldtDefect`), the one used by the CM, totally real and multiquadratic cases on prove2.me. Write $E = \mathcal{O}_K^\times$, embedded diagonally in the semilocal units $U = \prod_{\mathfrak{v} \mid p} \mathcal{O}_{\mathfrak{v}}^\times$, and $\overline{E} = \bigcap_{n \ge 1} E \cdot U^{p^n}$. The defect is $\operatorname{rank}(K) - \mathbb{Z}_p\text{-rk}(\overline{E})$, with $\operatorname{rank}(K) = r_1 + r_2 - 1$. Here $\mathbb{Z}_p\text{-rk}(\overline{E})$ is the largest $n \le [K:\mathbb{Q}]$ for which some injective continuous additive map $\mathbb{Z}_p^n \to U$ takes values in $\overline{E}$, and the subtraction is truncated. So the statement says that $\overline{E}$ contains an injective continuous image of $\mathbb{Z}_p^{\,r_1 + r_2 - 1}$.
--
--   Source: OpenAI's preprint *The conjectures of Leopoldt and Gross–Kuz’min* (December 11, 2026), Theorem 1.2(i), published on prove2.me as [`OAI.NumberTheory.Transcendence.PadicLogarithms.leopoldt`](https://prove2.me/theorems/535f88ae-05e1-5c33-9654-d5cb6b6f8973). That statement says that the matrix of $p$-adic logarithms of a system of fundamental units, over all embeddings $K \to \mathbb{C}_p$, has rank $r_1 + r_2 - 1$. This one states the same conjecture in the platform's defect encoding.
-- source:
--   OpenAI, The conjectures of Leopoldt and Gross–Kuz’min, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/paper.pdf, p. 3, Theorem 1.2(i) (Leopoldt’s conjecture); stated in the encoding of Definitions.Def_LeopoldtDefect (the Leopoldt defect Z-rk(E) - Z_p-rk(closure of E) vanishes)

import Definitions.hex_ac.hex_4a.Def_LeopoldtDefect

namespace Leopoldt

theorem leopoldtConjecture (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K] :
    LeopoldtConjecture p K := by
  sorry

end Leopoldt
