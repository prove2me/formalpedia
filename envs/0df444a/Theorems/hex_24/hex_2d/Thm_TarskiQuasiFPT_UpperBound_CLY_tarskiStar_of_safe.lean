-- Prove2me | Theorems.hex_24.hex_2d.Thm_TarskiQuasiFPT_UpperBound_CLY_tarskiStar_of_safe
-- name    : TarskiQuasiFPT.UpperBound.CLY.tarskiStar_of_safe
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:08:31.522284+00:00
-- url     : https://prove2.me/theorems/242dc998-11cf-5f6e-87bc-44270ebbaad0
-- title:
--   Tarski$^*$ reduces to SafeTarski$^*$ with one extra query
-- statement:
--   Fix $n,k\ge 0$ and $B\in\mathbb N$. Suppose there is a deterministic decision tree that, against every **safe** labelled function $g:[n]^k\to[n]^k\times\{\pm1\}$ (monotone in all $k+1$ coordinates and with a unique fixed point on every slice), outputs a solution of $g$ (a point $x$ with $(x,0)\preceq g(x)$ or $g(x)\preceq(x,0)$) after at most $B$ queries. Then there is a deterministic decision tree that, against every **monotone** labelled function $f:[n]^k\to[n]^k\times\{\pm1\}$, outputs a solution of $f$ after at most $B+1$ queries.
--
--   In complexity terms,
--
--   $$\mathrm{Tarski}^*(n,k)\le \mathrm{SafeTarski}^*(n,k)+1 .$$
--
--   This is the direction of Theorem 4 of the source (the equality $\mathrm{Tarski}^*=\mathrm{SafeTarski}^*$ of [CLY23, CLY26]) that is needed for the upper bound of Theorem 2: algorithms designed for safe functions can be run on arbitrary monotone inputs. The reduction simulates the safe algorithm, feeding it the answers of a safe partial-information function that is updated after every query.
--
--   **Formalization Note** Decision trees receive the whole answer $f(x)$ at each query; the extra query is spent on the output of the simulated safe algorithm.
-- source:
--   Chen–Li–Yannakakis, Reducing Tarski to Unique Tarski (in the black-box model), CCC 2023, LIPIcs 264:21, Algorithm 1, Theorem 15, Lemma 16 (https://doi.org/10.4230/LIPIcs.CCC.2023.21); Chen–Li–Yannakakis, The Mystery Deepens, arXiv:2604.00268, Appendix A (Algorithm 4, Theorem 3, Theorem 4, Lemma 17); cited as Theorem 4 in Chen–Gao–Li–Rubinstein–Yannakakis, STOC 2027 submission #403, p. 4

import Mathlib
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_e3.hex_d6.Def_TarskiQuasiFPT_UpperBound_Grid
import Definitions.hex_ae.hex_3f.Def_TarskiQuasiFPT_UpperBound_QueryComplexity
import Definitions.hex_8a.hex_5e.Def_TarskiQuasiFPT_UpperBound_QueryAnswerSets

set_option autoImplicit false

open QAlgorithms

namespace TarskiQuasiFPT.UpperBound

/-- (CLY23/CLY26 reduction, query-for-query plus one) A decision tree solving `Tarski*` on safe
inputs with `B` queries yields one solving it on all monotone inputs with `B + 1` queries. -/
theorem CLY.tarskiStar_of_safe {n k : ℕ} (B : ℕ)
    (hU : ∃ U : DecisionTree (Point n k) (Point n k × Label) (Point n k),
      ∀ g : Point n k → Point n k × Label, IsSafe g → IsSolution g (U.eval g) ∧ U.queries g ≤ B) :
    ∃ T : DecisionTree (Point n k) (Point n k × Label) (Point n k),
      ∀ f : Point n k → Point n k × Label, Monotone f →
        IsSolution f (T.eval f) ∧ T.queries f ≤ B + 1 := by sorry

end TarskiQuasiFPT.UpperBound
