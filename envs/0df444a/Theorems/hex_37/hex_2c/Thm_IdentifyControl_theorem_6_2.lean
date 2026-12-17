-- Prove2me | Theorems.hex_37.hex_2c.Thm_IdentifyControl_theorem_6_2
-- name    : IdentifyControl.theorem_6_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:58:29.413353+00:00
-- url     : https://prove2.me/theorems/372cdf46-1948-557d-8e0a-6b39b8f37050
-- title:
--   Theorem 6.2 — unless P = NP no $\tfrac14\ln|X|$-approximation for minimum identifying sets of an explicit $X$
-- statement:
--   Unless $\mathrm P=\mathrm{NP}$, there is no polynomial-time $\tfrac14\ln|X|$-approximation for the problem: given $X\subseteq\{0,1\}^E$ (as a list), find an identifying set $S$ for $X$ minimizing $|S|$. In the stated form: for every threshold $n_0$, no polynomial-time algorithm that always outputs an identifying set achieves $|S|\le\tfrac14\ln|X|\cdot|S'|$ for all identifying $S'$ on all instances with $|X|\ge n_0$.
--
--   Differences from the source:
--   - generalization: no (1/4) ln|X|-approximation (the ratio bound on all instances) → for every threshold n₀, no algorithm meeting the ratio on all instances with |X| ≥ n₀; reason: the ratio is below 1 on small instances (e.g. X = {(0), (1)}), where no algorithm meets it, which would make the printed claim true without P ≠ NP; n₀ = 0 is the printed claim and the proof uses only large instances (|U| > 32)
--   - encoding: an α-approximation algorithm (polynomial time, feasible output of size at most α·OPT) → a Turing machine of the published CookPvsNP model (polynomial-time computable map or language in P) on binary instance codes over Fin 3 (IdentifyControl.Encoding); reason: the standard model for discrete inputs; the codes are polynomially equivalent to adjacency-list codes
--   - encoding: X ⊆ {0,1}^E given explicitly, |X| → a list of 0/1 vectors on Fin m; |X| the number of distinct listed vectors; reason: the paper's input model of Section 6
-- source:
--   Klimm and Matuschke, When to Identify Is to Control: On the Controllability of Combinatorial Optimization Problems, arXiv:2602.16311v1, Theorem 6.2, p. 18 (PDF 19)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_6b.hex_3f.Def_IdentifyControl_Complexity

set_option autoImplicit false

namespace IdentifyControl

/-- **Theorem 6.2** (Klimm and Matuschke, arXiv:2602.16311v1, Theorem 6.2, p. 18 (PDF 19)). Unless
`P = NP`, there is no `(1/4) ln |X|`-approximation for the following problem: given `X ⊆ {0, 1}^E`,
find an identifying set `S` for `X` minimizing `|S|`.

**Formalization Note** `X` is given as an explicit list (`ExplicitInst`, code `ExplicitInst.enc`);
`|X|` is the number of distinct listed vectors. An approximation algorithm is a polynomial-time
computable map (`CookPvsNP`) from codes to arc-set codes whose output is always identifying.
Generalization: the ratio `(1/4) ln |X|` is below `1` on small instances, where no algorithm meets
it (e.g. `X = {(0), (1)}`), which would make the printed claim true without `P ≠ NP`; the statement
excludes every algorithm that meets the ratio on all instances with `|X| ≥ n₀`, for every threshold
`n₀` (`n₀ = 0` is the printed claim). -/
theorem theorem_6_2 (hPNP : PneNP) :
    ∀ n₀ : ℕ, ¬ ∃ A : List Sym → List Sym, CookPvsNP.PolyTimeComputable A ∧
      ∀ I : ExplicitInst, ∃ S : Finset (Fin I.m), A I.enc = encSet S ∧
        IsIdentifying I.toSet S ∧
        (n₀ ≤ I.card → ∀ S' : Finset (Fin I.m), IsIdentifying I.toSet S' →
          (S.card : ℝ) ≤ (1 / 4) * Real.log I.card * S'.card) := by sorry

end IdentifyControl
