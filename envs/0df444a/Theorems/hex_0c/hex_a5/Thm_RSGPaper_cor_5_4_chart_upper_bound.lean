-- Prove2me | Theorems.hex_0c.hex_a5.Thm_RSGPaper_cor_5_4_chart_upper_bound
-- name    : RSGPaper.cor_5_4_chart_upper_bound
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-28T23:47:50.222227+00:00
-- url     : https://prove2.me/theorems/0ca5d0cd-e266-58a1-bc8c-4f1448cbdd90
-- title:
--   Quasi-polynomial RSG recognition in charts containing $\operatorname{Aut}(G)$
-- statement:
--   There is a constant $C$ and a deterministic algorithm which, given a connected graph $G$ on $n\ge2$ vertices together with a binary chart that allows every automorphism of $G$, decides whether $G$ is a Riemannian symmetric graph within
--   $$2^{C(\log_2 n)^4}$$
--   steps.
--
--   **Formalization Note** Algorithms are deterministic finite multi-stack Turing machines (Mathlib's `TM2`) with Boolean input and output alphabets, counted in machine steps. Graphs are encoded as the vertex count $n$ in unary, a separator, and the row-major adjacency matrix; 3-CNF formulas use the binary encoding of the published `rsg_recognition_core` module. Since variable indices can be arbitrarily large, every $3$-SAT bound carries a factor polynomial in the input length $|w|$, and $s+1$ replaces $s$ so that the bounds are positive at $s=0$. The hypotheses of connectivity and $n\ge2$ are those of Theorem 5.3, on which the corollary rests.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs: Structure, Classification and Computational Complexity, manuscript (ETH Zürich), 27 November 2026, Corollary 5.4, first sentence (p. 11)

import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Mathlib.Analysis.SpecialFunctions.Log.Base

open RSGRecognition

namespace RSGPaper

theorem cor_5_4_chart_upper_bound :
    ∃ (C : ℕ) (M : Turing.TM2ComputableAux Bool Bool) (dec : Word → Bool),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj) (ch : BinaryChart (Fin n)),
        G.Connected → 2 ≤ n → (∀ g ∈ GraphAut G, InChart ch g) →
          (dec (chartInstanceWord G adj ch) = true ↔ IsRSG G) ∧
          RunsWithin Computability.encodeBool M dec (chartInstanceWord G adj ch)
            ((2 : ℝ) ^ ((C : ℝ) * Real.logb 2 n ^ 4)) := by sorry

end RSGPaper
