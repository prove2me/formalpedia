-- Prove2me | Theorems.hex_35.hex_43.Thm_LinearSAT_linear_sat_implies_p_eq_np
-- name    : LinearSAT.linear_sat_implies_p_eq_np
-- status  : Open
-- author  : @kaoru123XD
-- created : 2026-12-19T01:18:30.756152+00:00
-- url     : https://prove2.me/theorems/3543c36e-b935-5ca0-9953-54de8a958e50
-- title:
--   Linear-time SAT on an admissible model would imply $\mathrm P=\mathrm{NP}$
-- statement:
--   Suppose some admissible deterministic model has one program deciding unrestricted SAT correctly within $C(n+1)$ steps on every $n$-bit string, for a fixed $C\ge1$. This uses the model choice and simulation condition of `LinearSAT.Models`. Rejection includes all malformed inputs. Use deterministic and nondeterministic polynomial-time multitape machines for $\mathrm P$ and $\mathrm{NP}$, respectively. Then
--
--   $$
--   \mathrm{SAT}\in\mathrm{DTIME}(n)\quad\Longrightarrow\quad
--   \forall L\subseteq\{0,1\}^*,\quad L\in\mathrm P\iff L\in\mathrm{NP}.
--   $$
--
--   The implication requires polynomial Turing time for a linear computation under each reference convention. Its conclusion concerns polynomial time. It leaves the cost of reductions and the exact running times of the resulting deciders open.
-- source:
--   S. Cook, The P versus NP Problem, Clay Mathematics Institute, pp. 4–5, Definitions 3–4, Proposition 1(c) and the Satisfiability paragraphs. https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf#page=4 Proposition 1(c) for this encoding with an additional polynomial simulation obligation. Mission definition LinearSAT.Models, §Mathematical setting. The simulation criterion and the bounded local updates are conventions of this mission. For historical context on cost models see S. A. Cook and R. A. Reckhow, Time bounded random access machines, JCSS 7 (1973), 354–375. https://doi.org/10.1016/S0022-0000(73)80029-7 TCS500 Atlas, Group A, Computation.lean, AtlasA.pack, pair, codeNat, Class, P, NP, FP, Reduction and CompleteNP. https://prove2.me/theorems/59d04fc9-8a36-5937-a660-4117fc7edd1d

import Definitions.hex_16.hex_1d.Def_LinearSAT_Models

open AtlasA LinearSAT

theorem LinearSAT.linear_sat_implies_p_eq_np (h : SAT ∈ Models.DTIME (fun n => n)) :
    ∀ L : Lang, P L ↔ NP L := by sorry
