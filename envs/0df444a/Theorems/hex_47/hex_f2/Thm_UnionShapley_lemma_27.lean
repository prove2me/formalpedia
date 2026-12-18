-- Prove2me | Theorems.hex_47.hex_f2.Thm_UnionShapley_lemma_27
-- name    : UnionShapley.lemma_27
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:37.06558+00:00
-- url     : https://prove2.me/theorems/47f2eb88-4e31-5852-bbfe-506f2d134779
-- title:
--   Lemma 27 — Singleton-Efficiency fixes singleton synergy weights
-- statement:
--   If a synergy semivalue satisfies Singleton-Efficiency, then its weights satisfy $p_t^1=1/t$ for every positive $t$.
--
--   Differences from the source:
--   - encoding: games (N, v) on arbitrary finite player sets N with v : 2^N → ℝ; values are functions of such games → players are natural numbers, N : Finset ℕ, and v : Finset ℕ → ℝ is read on subsets of N; PlayerValue/GroupValue bundle locality (they depend on v only through restrictGame N v); reason: one fixed infinite player universe in which every finite player set occurs, as the paper's Null Player Out and its infinite weight families presuppose; locality makes a Lean value exactly a function of the game (N, v)
-- source:
--   Kępczyński and Skibski, arXiv:2505.21122v4, Lemma 27, p. 33 (PDF 33)

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core

namespace UnionShapley

/-- Kępczyński–Skibski, Lemma 27. -/
theorem lemma_27 (φ : GroupValue) (p : ℕ → ℕ → ℝ)
    (hp : AdmissibleWeights p) (hrep : RepresentsSynergyWeights φ p)
    (heff : SingletonEfficiency φ) :
    ∀ t, 1 ≤ t → p t 1 = 1 / (t : ℝ) := by sorry

end UnionShapley
