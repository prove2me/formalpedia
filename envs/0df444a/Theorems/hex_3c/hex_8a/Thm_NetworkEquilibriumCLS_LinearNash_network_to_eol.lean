-- Prove2me | Theorems.hex_3c.hex_8a.Thm_NetworkEquilibriumCLS_LinearNash_network_to_eol
-- name    : NetworkEquilibriumCLS.LinearNash.network_to_eol
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:46:04.215161+00:00
-- url     : https://prove2.me/theorems/3c8acb3c-16b7-5cc8-9ac9-884372a19e59
-- title:
--   Network-Congestion-Nash lies in PPAD
-- statement:
--   **PPAD membership of exact equilibria in linear network congestion games.** There is an exponent $k$ such that the $k$-bounded Network-Congestion-Nash problem reduces in polynomial time to End-of-Line.
--
--   The input is a directed network with unweighted players and homogeneous linear latencies $\ell_e(k)=\alpha_e k$. The answer is an exact rational mixed Nash equilibrium of length at most $(n+1)^k+k$, given as a polynomial-size list of paths with probabilities for every player. Concretely, there are polynomial-time maps $f$ and $g$. The map $f$ sends each instance to an End-of-Line instance, given by circuits $S,P$ on $\{0,1\}^m$ with source $0^m$. The map $g$ sends every End-of-Line solution to an exact equilibrium of the original game within the length bound.
--
--   This is the PPAD half of the CLS membership stated in the source after Theorem 5.1. The equilibria are piecewise-linear fixed points with exact rational solutions, which places the problem in PPAD by the framework of Filos-Ratsikas, Hansen, Høgh and Hollender.
--
--   **Formalization Note** End-of-Line is the platform definition `QuasiStrictNE.EndOfLine`. The reduction maps are polynomial-time Cook Turing-machine computable.
-- source:
--   Ioannis Anagnostides, Ioannis Panageas, Jingming Yan, STOC 2027 submission #653 (October 2026), p.14 (PDF 15), membership paragraph following Theorem 5.1; Filos-Ratsikas, Hansen, Høgh, Hollender, PPAD-membership for Problems with Exact Rational Solutions, STOC 2024, §4.3.1, Theorem 4.4

import Mathlib
import Definitions.hex_98.hex_93.Def_NetworkEquilibriumCLS_LinearNash_Complexity
import Definitions.hex_7b.hex_8d.Def_QuasiStrictNE_EndOfLine

namespace NetworkEquilibriumCLS.LinearNash

theorem network_to_eol : ∃ k : ℕ, SearchReduces (bounded networkSearch k) QuasiStrictNE.EndOfLine := by sorry

end NetworkEquilibriumCLS.LinearNash
