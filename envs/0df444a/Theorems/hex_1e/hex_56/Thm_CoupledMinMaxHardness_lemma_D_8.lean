-- Prove2me | Theorems.hex_1e.hex_56.Thm_CoupledMinMaxHardness_lemma_D_8
-- name    : CoupledMinMaxHardness.lemma_D_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:04.92897+00:00
-- url     : https://prove2.me/theorems/1e563fab-1094-52a4-94ce-ed036dfa4247
-- title:
--   Lemma D.8 (corrected: ∥F∥ ≤ √d and η ≤ 1) — selector values at the vertices of a Kuhn simplex are within κ + √(2ℓ/η) of z₀
-- statement:
--   Let $F,A,b$ be QuasiVI data with $F$, $A$, $b$ all $L$-Lipschitz, $Q(z)\neq\emptyset$ on the cube, and $\|F(z)\|\le\sqrt d$ on the cube. Let $0<\eta\le1$, $\gamma>0$, and let $v_0,\dots,v_d$ be the vertices of a Kuhn simplex of side $\mu$ numbered by color, $z_i=p_{\gamma,\eta}(v_i)$. Then $\|z_0-z_i\|\le\kappa+\sqrt{2\ell/\eta}$ for all $i\in[d]$, with $\kappa=2Ld\mu/\gamma$ and $\ell=2d\mu(4L\sqrt d/\gamma+L+\eta)$.
--
--   Differences from the source:
--   - reading: the QuasiVI instance of the construction has 'Lipschitzness constant L > 0' (p. 39) while Problem 8 names G for F and L for A, b → F, A and b are all L-Lipschitz (Promise L L); reason: the proof uses L as the Lipschitz constant of F ('z ↦ Φ_η(z̃, z) is √d(L + η)-Lipschitz', p. 40)
--   - correction: no bound on F beyond Lipschitz continuity (Problem 8) → added premise ∥F(z)∥ ≤ √d for z ∈ [0,1]^d; reason: the proof uses it ('∥F(z)∥ ≤ √d', pp. 37, 40); without it the bound fails for a large multiple of F; excluded: operators with ∥F(z)∥ > √d somewhere on the cube, which the membership reduction removes by rescaling F and ϵ
--   - correction: η > 0 arbitrary in the construction (p. 39) → added premise η ≤ 1; reason: the step Φ_η(z̄ᵢ, v₀) ≤ Φ_η(z₀, v₀) + ℓ (p. 41) needs 4Lµd^{3/2}(1+η)/γ ≤ 8Lµd^{3/2}/γ, i.e. η ≤ 1; Lemma D.12 always takes η ≤ 1; excluded: η > 1
--   - encoding: a panchromatic simplex of the Kuhn triangulation with cubelets of side µ, vertices numbered by color → vertices v = w ∘ σ of a simplex w₀, …, w_d with w_j = µk + µ∑_{l<j} e_{π(l)} in [0,1]^d, for k ∈ ℕ^d, permutations π, σ; reason: the Coxeter-Freudenthal-Kuhn simplices of p. 38 written explicitly
--   - correction: Problems 8-9: b : R^n → R^d and Q^ν(z̃) = {z : A(z̃)z ≤ b(z̃) + ν1_d} → b : [0,1]^d → R^n and ν1 with 1 ∈ R^n; reason: the printed types are inconsistent with A(z̃)z ∈ R^n; the proofs of Proposition B.2 (p. 34) and Lemma D.4 (p. 36) use b : [0,1]^d → R^n; only ill-typed data are excluded
--   - generalization: the vertices v₀, …, v_d of a panchromatic simplex of the HighD-Sperner instance, with η, µ, γ satisfying the construction inequalities γ + √dω ≤ ν and √d(1 + η)ω + d√dω/γ ≤ ϵ (pp. 39-40) → any Kuhn simplex of side µ with vertices numbered arbitrarily, any γ > 0 and 0 < η ≤ 1; no coloring condition and no construction inequality; reason: the proof (pp. 40-41) uses only that the vertices lie in one cubelet, Lemma D.5 and the strong convexity of Φ_η; the source setting is a special case
-- source:
--   arXiv:2411.03248v3, Lemma D.8, p. 40

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
import Definitions.hex_18.hex_78.Def_CoupledMinMaxHardness_QuasiVI
import Definitions.hex_83.hex_eb.Def_CoupledMinMaxHardness_Sperner

set_option autoImplicit false

namespace CoupledMinMaxHardness

/-- **Lemma D.8** (Bernasconi, Castiglioni, Celli and Farina, arXiv:2411.03248v3, Lemma D.8,
p. 40). "For all i ∈ [d] we have that ∥z₀ − zᵢ∥ ≤ κ + √(2ℓ/η)."

Here (pp. 39-40) `v₀, …, v_d` are the vertices of a simplex of the Kuhn triangulation into cubelets
of side `µ`, numbered by color, `zᵢ = p_{γ,η}(vᵢ)` with
`p_{γ,η}(z) = argmin_{z̃ ∈ Q^γ(z)} {F(z)ᵀz̃ + (η/2)∥z̃ − z∥²}`, `κ = 2Ldµ/γ` and
`ℓ = 2dµ(4L√d/γ + L + η)`.

**Formalization Note** The QuasiVI data have a single Lipschitz constant `L` for `F`, `A` and `b`
(p. 39: "Lipschitzness constant L > 0") and `Q(z) ≠ ∅` on the cube; `γ, η, µ > 0`. Two premises used
by the proof are added: `∥F(z)∥ ≤ √d` on the cube (p. 40: "(∥F(z)∥ ≤ √d)-Lipschitz") and `η ≤ 1`
(the step `… ≤ Φ_η(z₀, v₀) + ℓ` on p. 41 needs `4Lµd^{3/2}(1+η)/γ ≤ 8Lµd^{3/2}/γ`; Lemma D.12 takes
`η ≤ 1`). The statement is made for every Kuhn simplex of side `µ` and every `γ, η, µ > 0`: the
panchromatic coloring and the construction inequalities `γ + √dω ≤ ν`,
`√d(1 + η)ω + d√dω/γ ≤ ϵ` of p. 39, which surround the printed lemma, are not assumed
(generalization). -/
theorem lemma_D_8 {d n : ℕ} (P : QVIFun d n) (L : ℝ) (hP : P.Promise L L)
    (hF : ∀ z ∈ cube d, nrm (P.F z) ≤ Real.sqrt d) (η μ γ : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (v : Fin (d + 1) → Fin d → ℝ) (hv : IsColoredKuhnSimplex μ v) :
    ∀ i : Fin d, nrm (sel P γ η (v 0) - sel P γ η (v i.succ)) ≤
      kappaP d L μ γ + Real.sqrt (2 * ellP d L η μ γ / η) := by sorry

end CoupledMinMaxHardness
