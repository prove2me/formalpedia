-- Prove2me | Theorems.hex_16.hex_1e.Thm_ShiAuthentication_BA_Gen_solvesBA_of_matchBound
-- name    : ShiAuthentication.BA.Gen.solvesBA_of_matchBound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:57:13.036283+00:00
-- url     : https://prove2.me/theorems/161e561f-d1a4-5063-a2af-9ba6f440e1f4
-- title:
--   $\Pi_{\mathrm{BA}}$ solves BA for every matching functional between $\nu$ and $\tau$
-- statement:
--   Let $n\ge 3$, $2t<n$, and let the authentication graph $G$ satisfy the three-set condition. Let $\mathrm{mm}$ be any functional on finite edge sets with
--
--   $$
--   \nu(E)\;\le\;\mathrm{mm}(E)\;\le\;\tau(E),
--   $$
--
--   i.e. $\mathrm{mm}(E)$ is at most the size of every vertex cover of $E$ and at least the size of every matching in $E$ (`MatchBound mm`). Then the phase-king protocol $\Pi_{\mathrm{BA}}$ built from $\Pi_{\mathrm{GBA}}$ and $\Pi_{\mathrm{Confirm}}$ with output rule $|\mathrm{Supp}_p|-\mathrm{mm}(\Gamma_p)\ge n-t$ solves Byzantine agreement on $G$ with round bound $5(t+1)$, in both the public-graph and the local-table setting: for every injective designated key assignment, every input, every fault set $F$ with $|F|\le t$, every admissible encoding budget and every admissible execution, all honest parties decide by round $5(t+1)$, honest outputs agree, and a common honest input is the output.
--
--   For $\mathrm{mm}=\nu$ this is the correctness part of Theorem 4.6. The proof follows Lemma 4.4 (validity via the vertex cover $\mathrm{Supp}_p\cap F$, weak consistency via Kőnig's theorem on the honest–faulty conflicts and the three-set condition), Lemma 4.5 (graded agreement) and the phase-king argument of Theorem 4.6.
-- source:
--   Shi, The Authentication Complexity of Byzantine Consensus, STOC 2027 submission #203, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/203.pdf, Lemma 4.4 (p. 18, proof pp. 19–20), Lemma 4.5 (pp. 20–21), Theorem 4.6 (p. 21, proof pp. 21–22)

import Definitions.hex_15.hex_28.Def_ShiAuthentication_BA_Generic

set_option autoImplicit false

namespace ShiAuthentication.BA.Gen

theorem solvesBA_of_matchBound (mm : Finset (ℕ × ℕ) → ℕ) (hmm : MatchBound mm) (n t : ℕ)
    (hn : 3 ≤ n) (ht : 2 * t < n) (G : AuthGraph n) (hG : ThreeSetCondition G t)
    (mode : Knowledge) : SolvesBA (PiBA mm) mode t G (5 * (t + 1)) := by sorry

end ShiAuthentication.BA.Gen
