-- Prove2me | Theorems.hex_47.hex_a5.Thm_SutterCapApprox_lemma_3_10
-- name    : SutterCapApprox.lemma_3_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:22.268762+00:00
-- url     : https://prove2.me/theorems/47a508b1-5014-5f37-b50d-b66c0c6aebe0
-- title:
--   Lemma 3.10: $f_\lambda(x)=\operatorname{tr}\rho_x\lambda-H(\rho_x)$ is $L_f$-Lipschitz on $R$ uniformly in $\lambda\in\Lambda$
-- statement:
--   Let $R\subseteq\mathbb R_{\ge0}$ be compact and nonempty, $x\mapsto\rho_x$ a map from $R$ to the density matrices on $\mathbb C^M$ with $\gamma=\min_{x\in R}\min\operatorname{spec}\rho_x>0$ (Assumption 3.6) which is $L$-Lipschitz in trace norm (Assumption 3.9(ii)). Then $f_\lambda(x):=W\lambda(x)-H(\rho_x)$, $W\lambda(x)=\operatorname{tr}\rho_x\lambda$, is Lipschitz continuous on $R$ uniformly in $\lambda\in\Lambda=\{\|\lambda\|_F\le M\log(\gamma^{-1}\vee e)\}$ with constant $L_f:=L(M\log(\gamma^{-1}\vee e)+\sqrt M\log(\frac1{\gamma e}\vee e))$.
--
--   Differences from the source:
--   - encoding: γ = min_{x ∈ R} min spec ρ_x (Assumption 3.6, standing) → hypothesis 0 < γ with γ the infimum over the nonempty R; reason: the constant L_f and Λ are defined through γ; the infimum is attained for continuous ρ on compact R
--   - encoding: Wλ(x) = tr[ρ_x λ] → real part of tr(ρ_x λ); reason: real for Hermitian ρ_x, λ
--   - encoding: dim H = M → hypothesis 1 ≤ M; reason: the paper's Hilbert space is nonzero
-- source:
--   D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, Efficient Approximation of Quantum Channel Capacities, arXiv:1407.8202v1, Lemma 3.10, p. 13

import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_99.hex_7b.Def_SutterCapApprox_Basic
import Definitions.hex_90.hex_16.Def_SutterCapApprox_Discrete
import Definitions.hex_8c.hex_9b.Def_SutterCapApprox_Algorithms
import Definitions.hex_73.hex_02.Def_SutterCapApprox_Continuous
open Matrix MeasureTheory
open ShadowTomography.QuantumLB (vnEntropy)

set_option autoImplicit false

namespace SutterCapApprox

/-- Lemma 3.10, arXiv:1407.8202v1, p. 13. For a cq channel on a compact input alphabet
`R ⊆ ℝ_{≥0}` with Assumption 3.6 (`γ = min_{x ∈ R} min spec ρ_x > 0`), Assumption 3.9(ii)
(`x ↦ ρ_x` is `L`-Lipschitz in trace norm) implies that `f_λ(x) := Wλ(x) − H(ρ_x)`,
`Wλ(x) = tr[ρ_x λ]`, is Lipschitz continuous on `R` uniformly in `λ ∈ Λ` with constant
`L_f = L (M log(γ⁻¹ ∨ e) + √M log(1/(γe) ∨ e))`. -/
theorem lemma_3_10 {M : ℕ} (hM : 1 ≤ M) (R : Set ℝ) (hRc : IsCompact R) (hR0 : R ⊆ Set.Ici 0)
    (hRne : R.Nonempty)
    (ρ : ℝ → Matrix (Fin M) (Fin M) ℂ) (hρ : ∀ x ∈ R, SuperaddPerm.IsDensity (ρ x))
    (hγ : 0 < gammaR ρ R) (L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ x1 ∈ R, ∀ x2 ∈ R, SuperaddPerm.traceNorm (ρ x1 - ρ x2) ≤ L * |x1 - x2|) :
    ∀ lam ∈ LamBall M (lamRadius M (gammaR ρ R)), ∀ x1 ∈ R, ∀ x2 ∈ R,
      |((ρ x1 * lam).trace.re - vnEntropy (ρ x1)) - ((ρ x2 * lam).trace.re - vnEntropy (ρ x2))|
        ≤ lipF M (gammaR ρ R) L * |x1 - x2| := by sorry

end SutterCapApprox
