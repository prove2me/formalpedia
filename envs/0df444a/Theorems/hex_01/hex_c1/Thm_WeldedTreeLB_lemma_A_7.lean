-- Prove2me | Theorems.hex_01.hex_c1.Thm_WeldedTreeLB_lemma_A_7
-- name    : WeldedTreeLB.lemma_A_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:44.601248+00:00
-- url     : https://prove2.me/theorems/01c14613-58ea-59c7-9643-e3c6a9c761a6
-- title:
--   Lemma A.7 — norm bound on K_0 and preimages of norm at most 2‖h‖
-- statement:
--   In a sector arising from a color-word state, under (115): for every $f\in K_0=K\cap B^\perp$, $\|(I-G)f\|^2\le(16t^4/\sqrt N)\|f\|^2$ and $\|Mf\|\ge\tfrac12\|f\|$ (126); every $h\in H_\sigma$ has a preimage $f\in K_0$ with $Mf=h$ and $\|f\|\le2\|h\|$ (127).
--
--   Differences from the source:
--   - encoding: n even (N = 2^n) → Even n ∧ 2 ≤ n; reason: at n = 0 each root is its own leaf, so leaf colors and the welds are undefined; every even n ≥ 2 is covered
--   - reading: the lesser color on "the lower child" (p. 11) → the lesser color on the child (2a+1)_{d+1}, the greater on (2a)_{d+1}; reason: a picture convention; the other choice is the image under a tree symmetry preserving the ensemble
--   - reading: "a fixed sector" (p. 18; Appendix A) → σ : Sector n with σ.Realized (some nonzero color-word state lies in σ, and each core C_i is nonempty and connected); reason: sectors are the classes of color-word states, and their cores C_1, …, C_q are the components of the abstract core forest (p. 18); data not arising from any state, or splitting or merging components, is not a sector
--   - reading: "a placement is good if distinct ordinary components … occupy distinct blocks", with ordinary and weld edges defined "for a placement of positive µ-probability" (p. 33) → Good σ φ requires 0 < μ(φ) and that distinct ordinary components occupy distinct blocks; reason: the source defines ordinary components only for positive-probability placements; on vectors √μ·f the null placements carry no weight
--   - encoding: L²(μ) and L²(μ_i), functions of placements → vectors √μ·f in ℂ^{placements} (μ-null functions identified with 0); reason: the map f ↦ √μ·f is the isometry of L²(μ) onto its image
--   - encoding: "M_σ f = h", identifying functions on good placements with Σ_ϕ √μ(ϕ) f(ϕ)|D_ϕ⟩ (113) → iota σ (Mop σ f) = h; reason: the identification (113) made explicit
--   - encoding: assumption (115): t ≥ 1, Σ_i t_i ≤ t, τ = t²/N^{1/4} ≤ 1/64 (p. 35) → Assume115 σ t; reason: literal
-- source:
--   Carolan, Childs, Coudron, Gilani, A quantum lower bound for path finding in welded trees, arXiv:2609.26712v1, Lemma A.7, p. 38

import Mathlib
import Definitions.hex_99.hex_b4.Def_WeldedTreeLB_Basic
import Definitions.hex_0c.hex_e0.Def_WeldedTreeLB_Welded
import Definitions.hex_6d.hex_6b.Def_WeldedTreeLB_Oracle
import Definitions.hex_7c.hex_02.Def_WeldedTreeLB_ColorWord
import Definitions.hex_0b.hex_55.Def_WeldedTreeLB_Params
import Definitions.hex_90.hex_21.Def_WeldedTreeLB_CoreRead
import Definitions.hex_5a.hex_b8.Def_WeldedTreeLB_Placement

namespace WeldedTreeLB

/-- **Lemma A.7** (Norm bound and bounded preimages; arXiv:2609.26712v1, Lemma A.7, p. 38,
eqs. (126), (127)). In a sector arising from a color-word state, under (115): for every
`f ∈ K_0 = K ∩ B^⊥`, `‖(I − G)f‖² ≤ (16t⁴/√N)‖f‖²` and `‖Mf‖ ≥ ½‖f‖`; and every `h ∈ H_σ` has a
preimage `f ∈ K_0` with `Mf = h` (under the identification (113)) and `‖f‖ ≤ 2‖h‖`. -/
theorem lemma_A_7 (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) (σ : Sector n) (hσ : σ.Realized) (t : ℕ)
    (ht : Assume115 σ t) :
    (∀ f ∈ K0 σ, ‖(1 - Gop σ) f‖ ^ 2 ≤ 16 * (t : ℝ) ^ 4 / Real.sqrt ((2 : ℝ) ^ n) * ‖f‖ ^ 2 ∧
      ‖f‖ / 2 ≤ ‖Mop σ f‖) ∧
    ∀ h ∈ Hsec σ, ∃ f ∈ K0 σ, iota σ (Mop σ f) = h ∧ ‖f‖ ≤ 2 * ‖h‖ := by sorry

end WeldedTreeLB
