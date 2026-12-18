-- Prove2me | Theorems.hex_0c.hex_50.Thm_IntrinsicCutCost_theorem_D_3
-- name    : IntrinsicCutCost.theorem_D_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:29.443+00:00
-- url     : https://prove2.me/theorems/0c509a37-a054-5460-a640-2a75f2a4b141
-- title:
--   Theorem D.3: depth bound from weighted separators
-- statement:
--   Let $C$ be an exact circuit of Definition 2.2 measuring a stabilizer code (independent commuting signed generators) whose space $S$ has parameters $(\alpha,\eta)$ (Definition D.2). Suppose its $N$-vertex hardware graph has maximum degree $\Delta_{hw}>0$ and that all its induced subgraphs admit weighted separators of size at most $s_{hw}(N)$ (Definition D.1). Put $K_\eta=\lceil\log_{3/2}(2/\eta)\rceil$. If $0<s_{hw}(N)\le\eta n/4$, then
--
--   $$
--   \operatorname{depth}(C)\ge\frac{\alpha\eta}{16K_\eta}\cdot\frac n{\Delta_{hw}\,s_{hw}(N)}.
--   $$
--
--   For fixed $\alpha,\eta$ and $s_{hw}(N)=o(n)$ this is $\Omega(n/[\Delta_{hw}s_{hw}(N)])$.
--
--   **Formalization Note** The separator bound is a real number $s$ for the given graph; Definition D.1's "every induced subgraph with at most $N$ vertices" is every induced subgraph of the $N$-vertex graph.
--
--   Differences from the source:
--   - generalization: separator size bound s_hw(N) of Definition D.1 for a hardware family (every induced subgraph with at most N vertices) → separators of size at most s for every induced subgraph of the given hardware graph; reason: the proof applies the separator bound only to induced subgraphs of G_hw; an N-vertex graph of a family with bound s_hw(N) satisfies the Lean hypothesis with s = s_hw(N)
-- source:
--   Chia-Tung Chu, The Intrinsic Cost of Quantum Syndrome Extraction, arXiv:2609.39705v2, Theorem D.3, eqs. (D.26)-(D.29), pp. 59-60

import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer
import Definitions.hex_60.hex_71.Def_IntrinsicCutCost_Circuit
import Definitions.hex_ed.hex_d5.Def_IntrinsicCutCost_Separator

namespace IntrinsicCutCost

open Matrix

/-- Theorem D.3 (arXiv:2609.39705v2, p. 59, eqs. (D.26)-(D.27)): let an exact circuit of
Definition 2.2 measure a stabilizer space with parameters `(α, η)` (Definition D.2) on an
`N`-vertex hardware graph of maximum degree `Δ_hw > 0` whose induced subgraphs all admit weighted
separators of size at most `s_hw(N)` (Definition D.1).  With `K_η = ⌈log_{3/2}(2/η)⌉`, if
`0 < s_hw(N) ≤ ηn/4` then `depth(C) ≥ (αη/(16K_η)) · n/(Δ_hw s_hw(N))`. -/
theorem theorem_D_3 {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (α η : ℝ) (hp : HasParams C.space α η)
    (G : SimpleGraph V) (pos : D ↪ V) (hΔ : 0 < maxDeg G) (s : ℝ)
    (hs : HasWeightedSeparators G s) (hs0 : 0 < s) (hsη : s ≤ η * Fintype.card D / 4)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) :
    α * η / (16 * Keta η) * (Fintype.card D / (maxDeg G * s)) ≤ (c.depth : ℝ) := by sorry

end IntrinsicCutCost
