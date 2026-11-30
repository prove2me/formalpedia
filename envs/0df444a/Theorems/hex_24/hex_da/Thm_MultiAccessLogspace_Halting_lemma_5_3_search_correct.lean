-- Prove2me | Theorems.hex_24.hex_da.Thm_MultiAccessLogspace_Halting_lemma_5_3_search_correct
-- name    : MultiAccessLogspace.Halting.lemma_5_3_search_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:40:31.736475+00:00
-- url     : https://prove2.me/theorems/24daa38e-c53a-40b7-a753-e4d854f623e6
-- title:
--   Lemma 5.3: Sipser's search accepts iff the simulated run accepts
-- statement:
--   This is the correctness step of Sipser's search in the proof of Lemma 5.3: when the simulated machine does not fail, the depth-first search from $u_{\mathrm{acc}}$ finds $u_{\mathrm{start}}$ exactly when the machine accepts.
--
--   Let $f$ be the partial successor map on configurations $V$, let $S\subseteq V$ be the configurations whose random-tape head is at a position less than $N$, and let $u_{\mathrm{acc}}$ be the unique accepting configuration, a halting configuration. Suppose the run of $M$ from $u_{\mathrm{start}}$ halts after $k$ steps in a configuration $u_{\mathrm{end}}$, so $f^k(u_{\mathrm{start}})=u_{\mathrm{end}}$ and $f(u_{\mathrm{end}})$ is undefined, and suppose every configuration $f^i(u_{\mathrm{start}})$ with $i\le k$ lies in $S$. These are exactly the hypotheses guaranteed when neither bad event occurs. Then
--
--   $$
--   u_{\mathrm{start}}\in G''\iff u_{\mathrm{end}}=u_{\mathrm{acc}},
--   $$
--
--   where $G''$ is the set of configurations from which $u_{\mathrm{acc}}$ is reachable along a path inside $S$. The search over $G''$ therefore accepts iff $M$ accepts.
--
--   **Formalization Note** The successor map is `f : V → Option V`, and $f^n$ is the $n$-fold iterate of `Option.bind · f` on `Option V`.
-- source:
--   Hoza, Multi-Access Randomness Saves Space, Even for Halting Algorithms (STOC 2027 submission #92), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/92.pdf, Section 5.3, proof of Lemma 5.3 (PDF p. 13), paragraph 'Correctness': "If neither of these bad events occurs, then our algorithm outputs the correct answer."

import Mathlib

namespace MultiAccessLogspace.Halting

theorem lemma_5_3_search_correct {V : Type} (f : V → Option V) (S : Set V) (uacc ustart uend : V)
    (hacc : f uacc = none) (hend : f uend = none) (k : ℕ)
    (hk : (fun o => Option.bind o f)^[k] (some ustart) = some uend)
    (hS : ∀ i ≤ k, ∃ w ∈ S, (fun o => Option.bind o f)^[i] (some ustart) = some w) :
    (∃ n, (fun o => Option.bind o f)^[n] (some ustart) = some uacc ∧
        ∀ i ≤ n, ∃ w ∈ S, (fun o => Option.bind o f)^[i] (some ustart) = some w) ↔
      uend = uacc := by sorry

end MultiAccessLogspace.Halting
