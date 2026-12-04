-- Prove2me | Theorems.hex_29.hex_d3.Thm_HGASUndecidable_Main_guardedPaddingMapC_computable
-- name    : HGASUndecidable.Main.guardedPaddingMapC_computable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-04T06:45:12.698143+00:00
-- url     : https://prove2.me/theorems/29d3c758-9b76-5a15-94d6-3877768b8a91
-- title:
--   Theorem 2.1, step (ii) — the guarded code map built from the canonical padding code is computable
-- statement:
--   Fix $n_0,k_0,n,j$ with $\binom{n_0+k_0-1}{k_0}\le n$ and a map $f$ on codes. The guarded map sends a code $e$ to the canonical padding code of $f(e)$ when $e$ is a valid code of dimension $n_0$ and degree $2k_0+1$ and $f(e)$ is a valid cubic code of dimension $\binom{n_0+k_0-1}{k_0}$; otherwise it returns a fixed invalid code.
--
--   **Statement.** If validity of codes is a computable predicate, the canonical padding code map is computable and $f$ is computable, then the guarded map is computable.
--
--   **Formalization Note** This is the statement `HGASUndecidable.Main.guardedPaddingMap_computable` (proved) with the canonical padding code. The three computability facts are hypotheses, as there.
--
--   Differences from the source: none.
-- source:
--   Shevchenko, Liu, Liu (2026), arXiv:2610.12434 (SHA-256 72e185f4750fe9bb72a2f146b2802fa13a97dcdd4f66e0e762b703dc7ddd77a8), Lemma 6.1, printed p. 35 (PDF 37), and step (ii) of the proof of Theorem 2.1

import Definitions.hex_c1.hex_5f.Def_HGASUndecidable_Main_CanonicalCodes

namespace HGASUndecidable.Main

/-- The guarded code map built from the canonical padding code is computable, given a computable
validity check, computability of the canonical padding code, and a computable lift `f`. -/
theorem guardedPaddingMapC_computable
    (n₀ k₀ n j : ℕ) [DecidablePred ValidCode]
    (hn : Nat.choose (n₀+k₀-1) k₀ ≤ n) (f : ℕ → ℕ)
    (hv : ComputablePred ValidCode)
    (hp : Computable (paddingCodeC hn j)) (hf : Computable f) :
    Computable (guardedPaddingMapC n₀ k₀ n j hn f) := by sorry

end HGASUndecidable.Main
