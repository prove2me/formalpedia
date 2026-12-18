-- Prove2me | Theorems.hex_02.hex_cd.Thm_UnionShapley_lemma_24
-- name    : UnionShapley.lemma_24
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:41.633483+00:00
-- url     : https://prove2.me/theorems/02cdfd73-89a9-55a1-88fd-fe11d21ef609
-- title:
--   Lemma 24 — dividends of the merged game
-- statement:
--   For every game $(N,v)$ and coalition $S\subseteq N$, a dividend of the merged game $(N\setminus S\cup\{[S]\},v_{[S]})$ at a coalition $T$ containing the merged player $[S]$ is the sum of the original dividends $\Delta_v(T\setminus\{[S]\}\cup R)$ over every nonempty $R\subseteq S$; a dividend at a coalition not containing $[S]$ equals $\Delta_v(T)$.
--
--   Differences from the source:
--   - encoding: games (N, v) on arbitrary finite player sets N with v : 2^N → ℝ; values are functions of such games → players are natural numbers, N : Finset ℕ, and v : Finset ℕ → ℝ is read on subsets of N; PlayerValue/GroupValue bundle locality (they depend on v only through restrictGame N v); reason: one fixed infinite player universe in which every finite player set occurs, as the paper's Null Player Out and its infinite weight families presuppose; locality makes a Lean value exactly a function of the game (N, v)
--   - encoding: the merged player [S] of the game (N \ S ∪ {[S]}, v_[S]) → [S] is the fresh player mergedPlayer N = N.sup id + 1 ∉ N; mergeCarrier N S = insert [S] (N \ S); mergedGame N S v reads v(T \ {[S]} ∪ S) when [S] ∈ T; reason: the paper introduces [S] as a new player symbol; a fresh natural number realizes it inside the single player universe
-- source:
--   Kępczyński and Skibski, arXiv:2505.21122v4, Lemma 24, p. 28 (PDF 28)

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core

namespace UnionShapley

/-- Kępczyński–Skibski, Lemma 24: dividends of the merged game
`(N \ S ∪ {[S]}, v_[S])`, for every coalition `S ⊆ N`. -/
theorem lemma_24 (N S : Finset ℕ) (v : Game) (hSN : S ⊆ N)
    (T : Finset ℕ) (hT : T ⊆ mergeCarrier N S) :
    dividend (mergedGame N S v) T =
      if mergedPlayer N ∈ T then
        ∑ R ∈ S.powerset.filter Finset.Nonempty,
          dividend v (T.erase (mergedPlayer N) ∪ R)
      else dividend v T := by sorry

end UnionShapley
