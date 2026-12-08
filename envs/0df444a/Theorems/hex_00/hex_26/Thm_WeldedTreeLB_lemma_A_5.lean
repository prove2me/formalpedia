-- Prove2me | Theorems.hex_00.hex_26.Thm_WeldedTreeLB_lemma_A_5
-- name    : WeldedTreeLB.lemma_A_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:38.987819+00:00
-- url     : https://prove2.me/theorems/00265427-bc46-5681-9dc2-090515660760
-- title:
--   Lemma A.5 — uniform exploration estimates (118)–(121)
-- statement:
--   In a sector arising from a color-word state, under (115), for allowed anchors, with $t_i=|C_i|$ and $N=2^n$: (1) $\Pr_{\mu_i}[I_i\mid X_{i,a}=v]\le8t_i^2/\sqrt N$; (2) for anchors in distinct cores at positions in different blocks, $\Pr_{\mu_i\otimes\mu_j}[J_{ij}\mid X_{i,a}=v,X_{j,b}=w]\le8t_it_j/\sqrt N$; (3) for an anchor outside a block $B_u$, $\Pr_{\mu_i}[\text{core }i\text{ visits }B_u\mid X_{i,a}=v]\le8t_i/\sqrt N$; (4) if tracing the abstract path from $a$ to $r$ starting at $v$ requires a weld step, $\Pr_{\mu_i}[X_{i,r}\text{ is a block root}\mid X_{i,a}=v]\le8/\sqrt N$.
--
--   Differences from the source:
--   - encoding: n even (N = 2^n) → Even n ∧ 2 ≤ n; reason: at n = 0 each root is its own leaf, so leaf colors and the welds are undefined; every even n ≥ 2 is covered
--   - reading: the lesser color on "the lower child" (p. 11) → the lesser color on the child (2a+1)_{d+1}, the greater on (2a)_{d+1}; reason: a picture convention; the other choice is the image under a tree symmetry preserving the ensemble
--   - reading: "a fixed sector" (p. 18; Appendix A) → σ : Sector n with σ.Realized (some nonzero color-word state lies in σ, and each core C_i is nonempty and connected); reason: sectors are the classes of color-word states, and their cores C_1, …, C_q are the components of the abstract core forest (p. 18); data not arising from any state, or splitting or merging components, is not a sector
--   - encoding: assumption (115): t ≥ 1, Σ_i t_i ≤ t, τ = t²/N^{1/4} ≤ 1/64 (p. 35) → Assume115 σ t; reason: literal
--   - reading: "tracing the abstract path from a to r, starting at v, requires a weld step before reaching r" → RequiresWeld: in every positive-probability placement with X_{i,a} = v, a and r lie in different ordinary components; reason: ordinary steps are deterministic and the core is a tree, so the a–r path is ordinary exactly when tracing needs no weld
-- source:
--   Carolan, Childs, Coudron, Gilani, A quantum lower bound for path finding in welded trees, arXiv:2609.26712v1, Lemma A.5, p. 36

import Mathlib
import Definitions.hex_99.hex_b4.Def_WeldedTreeLB_Basic
import Definitions.hex_0c.hex_e0.Def_WeldedTreeLB_Welded
import Definitions.hex_6d.hex_6b.Def_WeldedTreeLB_Oracle
import Definitions.hex_7c.hex_02.Def_WeldedTreeLB_ColorWord
import Definitions.hex_0b.hex_55.Def_WeldedTreeLB_Params
import Definitions.hex_90.hex_21.Def_WeldedTreeLB_CoreRead
import Definitions.hex_5a.hex_b8.Def_WeldedTreeLB_Placement

namespace WeldedTreeLB

/-- **Lemma A.5** (Uniform exploration estimates; arXiv:2609.26712v1, Lemma A.5, p. 36,
eqs. (118)–(121)). In a sector arising from a color-word state, under (115) (`t ≥ 1`,
`∑_i |C_i| ≤ t`, `t²/N^{1/4} ≤ 1/64`), for allowed anchors, with `t_i = |C_i|`:
(1) `Pr_{μ_i}[I_i | X_{i,a} = v] ≤ 8t_i²/√N`; (2) for anchors in distinct cores at positions in
different blocks, `Pr_{μ_i⊗μ_j}[J_ij | X_{i,a} = v, X_{j,b} = w] ≤ 8t_it_j/√N`; (3) for an anchor
outside a block `B_u`, `Pr_{μ_i}[core i visits B_u | X_{i,a} = v] ≤ 8t_i/√N`; (4) if tracing the
abstract path from `a` to `r` starting at `v` requires a weld step, then
`Pr_{μ_i}[X_{i,r} is a block root | X_{i,a} = v] ≤ 8/√N`. -/
theorem lemma_A_5 (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) (σ : Sector n) (hσ : σ.Realized) (t : ℕ)
    (ht : Assume115 σ t) :
    (∀ i a v, AllowedAnchor σ i a v →
      condProbC σ i (EvI σ i) a v ≤ 8 * ((σ.core i).m : ℝ) ^ 2 / Real.sqrt ((2 : ℝ) ^ n)) ∧
    (∀ i j, i ≠ j → ∀ a v b w, AllowedAnchor σ i a v → AllowedAnchor σ j b w →
      blockOf v.1 ≠ blockOf w.1 →
      condProb2 σ i j (EvJ σ i j) a v b w ≤
        8 * (σ.core i).m * (σ.core j).m / Real.sqrt ((2 : ℝ) ^ n)) ∧
    (∀ i a v (β : Bool × ℕ), AllowedAnchor σ i a v → blockOf v.1 ≠ some β →
      condProbC σ i (VisitsBlock σ i β) a v ≤ 8 * (σ.core i).m / Real.sqrt ((2 : ℝ) ^ n)) ∧
    (∀ i a v r, AllowedAnchor σ i a v → RequiresWeld σ i a v r →
      condProbC σ i (fun φ => (φ r).1.depth = n / 2) a v ≤ 8 / Real.sqrt ((2 : ℝ) ^ n)) := by sorry

end WeldedTreeLB
