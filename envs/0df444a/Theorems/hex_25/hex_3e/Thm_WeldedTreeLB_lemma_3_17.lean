-- Prove2me | Theorems.hex_25.hex_3e.Thm_WeldedTreeLB_lemma_3_17
-- name    : WeldedTreeLB.lemma_3_17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:40.287422+00:00
-- url     : https://prove2.me/theorems/253ecada-471a-5e50-9186-17186a788bd7
-- title:
--   Lemma 3.17 — placement representation of each sector's color-word span
-- statement:
--   For every sector $\sigma$ arising from a color-word state (arbitrary fixed labels outside the blocks): $H_\sigma=M_\sigma K_\sigma$; for each core every $f_i\in K_i$ decomposes as $f_i=\sum_{a\in I_i}f_{i,a}$ with $f_{i,a}\in L^2(X_{i,a})$ and $\sum_a\|f_{i,a}\|^2\le\|f_i\|^2$ (78). If $\sum_i|C_i|\le t$ and $t^2N^{-1/4}\le1/64$, there is a subspace $K_{\sigma,0}\subseteq K_\sigma$ such that every $h\in H_\sigma$ has $f\in K_{\sigma,0}$ with $M_\sigma f=h$, $\|f\|\le2\|h\|$, $\|(I-M_\sigma)f\|\le\eta_t\|f\|$, $\eta_t=4t^2N^{-1/4}+t^2/N$ (79); the same holds for $H_\sigma\otimes\mathcal H(R)$, $K_{\sigma,0}\otimes\mathcal H(R)$ for every untouched finite register $R$; and $|1-S_\sigma|\le t^2/N$ on good placements.
--
--   Differences from the source:
--   - encoding: n even (N = 2^n) → Even n ∧ 2 ≤ n; reason: at n = 0 each root is its own leaf, so leaf colors and the welds are undefined; every even n ≥ 2 is covered
--   - reading: the lesser color on "the lower child" (p. 11) → the lesser color on the child (2a+1)_{d+1}, the greater on (2a)_{d+1}; reason: a picture convention; the other choice is the image under a tree symmetry preserving the ensemble
--   - reading: "a fixed sector" (p. 18; Appendix A) → σ : Sector n with σ.Realized (some nonzero color-word state lies in σ, and each core C_i is nonempty and connected); reason: sectors are the classes of color-word states, and their cores C_1, …, C_q are the components of the abstract core forest (p. 18); data not arising from any state, or splitting or merging components, is not a sector
--   - reading: "a placement is good if distinct ordinary components … occupy distinct blocks", with ordinary and weld edges defined "for a placement of positive µ-probability" (p. 33) → Good σ φ requires 0 < μ(φ) and that distinct ordinary components occupy distinct blocks; reason: the source defines ordinary components only for positive-probability placements; on vectors √μ·f the null placements carry no weight
--   - encoding: L²(μ) and L²(μ_i), functions of placements → vectors √μ·f in ℂ^{placements} (μ-null functions identified with 0); reason: the map f ↦ √μ·f is the isometry of L²(μ) onto its image
--   - encoding: "M_σ f = h", identifying functions on good placements with Σ_ϕ √μ(ϕ) f(ϕ)|D_ϕ⟩ (113) → iota σ (Mop σ f) = h; reason: the identification (113) made explicit
--   - reading: "there is a subspace K_{σ,0} ⊆ K_σ such that every h ∈ H_σ has an f satisfying (79)" (where f lives is not said) → f ∈ K_{σ,0}; reason: the proof sets K_{σ,0} = K_0 and proves (79) for f ∈ K_0 (p. 38)
--   - reading: "All statements allow … tensoring with untouched registers" → the preimage statement (79) is also stated on tensR (Hsec σ) R and tensR K_{σ,0} R with M ⊗ I and the identification ⊗ I, for every finite R; reason: the tensored form of the statements that need it; the operator facts are tensor-stable
--   - encoding: "‖I − S_σ‖ ≤ t²/N on good placements" → |1 − S_σ(ϕ)| ≤ t²/N for every good ϕ; reason: S_σ is a multiplication operator
-- source:
--   Carolan, Childs, Coudron, Gilani, A quantum lower bound for path finding in welded trees, arXiv:2609.26712v1, Lemma 3.17, p. 19

import Mathlib
import Definitions.hex_99.hex_b4.Def_WeldedTreeLB_Basic
import Definitions.hex_0c.hex_e0.Def_WeldedTreeLB_Welded
import Definitions.hex_6d.hex_6b.Def_WeldedTreeLB_Oracle
import Definitions.hex_7c.hex_02.Def_WeldedTreeLB_ColorWord
import Definitions.hex_0b.hex_55.Def_WeldedTreeLB_Params
import Definitions.hex_90.hex_21.Def_WeldedTreeLB_CoreRead
import Definitions.hex_5a.hex_b8.Def_WeldedTreeLB_Placement

namespace WeldedTreeLB

/-- **Lemma 3.17** (Placement representation; arXiv:2609.26712v1, Lemma 3.17, p. 19, eqs. (78), (79)).
For every sector `σ` arising from a color-word state (arbitrary fixed labels outside the blocks):
`H_σ = M_σ K_σ` (under the identification (113)); for each core every `f_i ∈ K_i` decomposes as
`f_i = ∑_{a ∈ I_i} f_{i,a}`, `f_{i,a} ∈ L²(X_{i,a})`, `∑_a ‖f_{i,a}‖² ≤ ‖f_i‖²`. If
`∑_i |C_i| ≤ t` and `t²N^{-1/4} ≤ 1/64`, there is a subspace `K_{σ,0} ⊆ K_σ` such that every
`h ∈ H_σ` has `f ∈ K_{σ,0}` with `M_σ f = h`, `‖f‖ ≤ 2‖h‖`, `‖(I − M_σ)f‖ ≤ η_t‖f‖`,
`η_t = 4t²N^{-1/4} + t²/N`, and `|1 − S_σ| ≤ t²/N` on good placements; the preimage statement also
holds after tensoring with any untouched finite register `R`. -/
theorem lemma_3_17 (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) (σ : Sector n) (hσ : σ.Realized) :
    ((Hsec σ : Set (Hil (WDb n))) = (fun f => iota σ (Mop σ f)) '' (Ksec σ : Set (Hil (Pl σ)))) ∧
    (∀ i, ∀ f ∈ Ki σ i, ∃ α, IsDirectSumElt σ i α ∧ Fsum σ i α = f ∧ dsNormSq σ i α ≤ ‖f‖ ^ 2) ∧
    (∀ t : ℕ, σ.size ≤ t → (t : ℝ) ^ 2 / quarterN n ≤ 1 / 64 →
      ∃ K0' : Submodule ℂ (Hil (Pl σ)), K0' ≤ Ksec σ ∧
        (∀ h ∈ Hsec σ, ∃ f ∈ K0', iota σ (Mop σ f) = h ∧ ‖f‖ ≤ 2 * ‖h‖ ∧
          ‖f - Mop σ f‖ ≤ (4 * (t : ℝ) ^ 2 / quarterN n + (t : ℝ) ^ 2 / (2 : ℝ) ^ n) * ‖f‖) ∧
        (∀ (R : Type) [Fintype R] [DecidableEq R], ∀ h ∈ tensR (Hsec σ) R,
          ∃ f ∈ tensR K0' R, iotaR σ R (onReg (Mop σ) f) = h ∧ ‖f‖ ≤ 2 * ‖h‖ ∧
            ‖f - onReg (Mop σ) f‖ ≤
              (4 * (t : ℝ) ^ 2 / quarterN n + (t : ℝ) ^ 2 / (2 : ℝ) ^ n) * ‖f‖) ∧
        ∀ φ, Good σ φ → |1 - Sfun σ φ| ≤ (t : ℝ) ^ 2 / (2 : ℝ) ^ n) := by sorry

end WeldedTreeLB
