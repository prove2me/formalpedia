-- Prove2me | Theorems.hex_0c.hex_74.Thm_AutobidInapprox_thm45_completeness
-- name    : AutobidInapprox.thm45_completeness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:33:58.019339+00:00
-- url     : https://prove2.me/theorems/0c745e01-0c70-53f6-8b93-237b71bc4f40
-- title:
--   Theorem 4.5 completeness: a labeling gives a sequence with revenue $\ge$ #satisfied clauses
-- statement:
--   This is the completeness half of the proof of Theorem 4.5.
--
--   Consider the Section 4.1 reduction instance for a label CSP with variables $z_1,\dots,z_d$ over a finite label set $\Sigma$ and clause set $\mathcal C$. It consists of $d$ label assignment gadgets scaled by $\eta\ge0$ (with $K\ge0$), and one clause autobidder and one clause item per clause. The clause autobidder values its item at $1+\epsilon$ ($\epsilon\ge0$), and each label autobidder active in the clause values it at $1/M$ ($M\ge1$).
--
--   Fix any labeling $z:[d]\to\Sigma$, any number of rounds $T\ge1$, and any slack $\beta\ge0$. Use the multipliers
--
--   $$
--   m_{(i,\sigma)} = \begin{cases} M & \sigma = z_i,\\ 1 & \sigma\neq z_i,\end{cases}\qquad m_C = 1 \quad (C\in\mathcal C)
--   $$
--
--   in every round. Then there is a second-price sequence with these multipliers that satisfies the $\beta$-approximate time-average RoS constraints (Definition 4.1), and its average revenue satisfies
--
--   $$
--   \frac1T\sum_{t=1}^T \mathrm{Revenue}\bigl(\boldsymbol m^{(t)}\bigr) \;\ge\; \bigl|\{C\in\mathcal C : z \text{ satisfies } C\}\bigr|.
--   $$
--
--   Applied to an optimal labeling, the average revenue is at least $\mathrm{OPT}(\mathcal C)$, the maximum number of simultaneously satisfiable clauses. Together with the soundness bound $3\delta|\mathcal C| + \mathrm{OPT}(\mathcal C)$, valid for every such sequence, this gives the gap used in Theorem 4.5. In the paper, completeness is witnessed by an autobidding equilibrium. Here it is witnessed directly by a constant sequence satisfying the preconditions of Definition 4.1, which is what the sequence version of the problem asks for.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.5 (p. 33, completeness: Revenue(m) >= OPT(C)), Section 4.1 (pp. 19-20), Definition 4.1 (pp. 18-19)

import Mathlib
import Definitions.hex_6f.hex_f3.Def_AutobidInapprox_CspInstance
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Completeness of the Section 4 reduction** (arXiv:2602.09110v1, proof of Theorem 4.5, p. 33:
"there is an autobidding equilibrium `(m, x)` — which in particular satisfies the preconditions of
Definition 4.1 — such that `Revenue(m) ≥ OPT(C)`"). For every labeling `z` of the CSP, every number
of rounds `T ≥ 1` and every slack `β ≥ 0`, the reduction instance `cspInstance` has a second-price
sequence satisfying the `β`-approximate time-average RoS constraints whose average revenue is at
least the number of clauses satisfied by `z`. In it, label `(i, z i)` uses multiplier `M`, every
other label and every clause autobidder uses `1`. -/
theorem thm45_completeness (d : ℕ) (L ι : Type) [Fintype L] [Fintype ι]
    (cl : ι → Finset (Fin d × L)) (η M K ε β : ℝ) (hη : 0 ≤ η) (hK : 0 ≤ K) (hM : 1 ≤ M)
    (hε : 0 ≤ ε) (hβ : 0 ≤ β) (z : Fin d → L) (T : ℕ) (hT : 1 ≤ T) :
    ∃ (m : ℕ → (Fin d × L) ⊕ ι → ℝ) (x : ℕ → (Fin d × L) ⊕ ι → (Fin d × Option L) ⊕ ι → ℝ),
      (cspInstance d L ι cl η M K ε).IsSecondPriceSeq T β m x ∧
      (∀ t i σ, m t (Sum.inl (i, σ)) = if σ = z i then M else 1) ∧
      (∀ t c, m t (Sum.inr c) = 1) ∧
      (((Finset.univ.filter (fun c => ∃ p ∈ cl c, z p.1 = p.2)).card : ℝ) ≤
        (cspInstance d L ι cl η M K ε).seqRevenue T m x) := by
  sorry

end AutobidInapprox
