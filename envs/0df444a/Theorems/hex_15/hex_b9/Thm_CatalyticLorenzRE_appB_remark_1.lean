-- Prove2me | Theorems.hex_15.hex_b9.Thm_CatalyticLorenzRE_appB_remark_1
-- name    : CatalyticLorenzRE.appB_remark_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:21:29.459137+00:00
-- url     : https://prove2.me/theorems/15b975e3-b440-537f-b48f-0bd7dc782908
-- title:
--   Appendix B, Remark 1 — probability mixtures of classical Rényi divergences keep Lorenz continuity, normalization, classical-catalytic monotonicity and uniform expansibility
-- statement:
--   **Appendix B, Remark 1.** Let $\pi$ be a probability measure on $(0,\infty)$ and $D_\pi=\int D_\alpha\,d\pi(\alpha)$ (classical Rényi orders). Then $\alpha\mapsto D_\alpha(X)$ is $\pi$-integrable for every finite classical $X$; $D_\pi$ is Lorenz continuous; $D_\pi(p\|p)=0$ for every probability vector $p$; $X\otimes Z\succ_LY\otimes Z$ for finite classical $X,Y,Z$ implies $D_\pi(X)\ge D_\pi(Y)$; and the associated entropy of $D_\pi$ is expansible on uniform distributions.
--
--   Differences from the source:
--   - reading: classical Rényi divergences, D_min, D_max (not printed; [51]) → D_α = (α−1)⁻¹ log₂ Σ_{q>0} p^α q^{1−α} (α ≠ 1), D₁ = Σ p log₂(p/q), D_min = −log₂ q(supp p), D_max = log₂ max_{q>0} p/q; reason: the standard definitions of [51], which the paper cites
--   - encoding: uniform continuity on L_R in ‖h_X − h_Y‖∞ (Definition 3) → `LorenzCont`: ∀ R ⩾ 1, ∀ ε > 0, ∃ δ > 0, X, Y ∈ L_R with |h_X(γ) − h_Y(γ)| ⩽ δ for all γ ⩾ 0 give |D X − D Y| ⩽ ε; reason: equivalent form of uniform continuity in the sup distance (non-strict inequalities after halving δ, ε)
--   - encoding: probability measure π on (0, ∞) → `π : Measure ℝ`, a probability measure with π(Iic 0) = 0; reason: same objects
--   - generalization: D_π = ∫ D_α dπ(α) (well defined: 0 ⩽ D_α ⩽ log R on L_R) → adds the conjunct that α ↦ D_α(X) is π-integrable for every finite classical X; reason: the integrability the remark uses is stated, so the Bochner integral is the paper's
--   - encoding: classical catalysis → X ⊗ Z ≻_L Y ⊗ Z for the diagonal pairs (Kronecker product); reason: the paper's embedding of classical pairs
--   - generalization: "Zero normalization" (D_π(1‖1) = 0, (26)) → D_π(p‖p) = 0 for every probability vector p; reason: each classical Rényi divergence vanishes on identical distributions, so the mixture does; the case p = (1) on one outcome is the paper's normalization
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, Appendix B, Remark 1, p. 14

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_2a.hex_0a.Def_CatalyticLorenzRE_Functionals
import Definitions.hex_0f.hex_c3.Def_CatalyticLorenzRE_Divergences

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-- **Appendix B, Remark 1** (arXiv:2607.01712v4, App. B, Remarks 1, p. 14). For every probability
measure `π` on `(0, ∞)`, `D_π = ∫ D_α dπ(α)` (classical Rényi orders; the integrand is integrable
on every finite classical pair) is Lorenz continuous, vanishes on identical distributions, is
monotone under classical catalysis, and its associated entropy is expansible on uniform
distributions. -/
theorem appB_remark_1 (π : Measure ℝ) (hπ : IsProbOnPos π) :
    (∀ X : CPair, X.IsFin → Integrable (fun α => renyiCl α X) π) ∧
    LorenzCont (renyiMix π) ∧
    (∀ (n : ℕ) (p : Fin n → ℝ), IsProb p → renyiMix π ⟨n, p, p⟩ = 0) ∧
    (∀ X Y Z : CPair, X.IsFin → Y.IsFin → Z.IsFin →
      LorenzGE (X.toPair.tensor Z.toPair) (Y.toPair.tensor Z.toPair) →
        renyiMix π Y ≤ renyiMix π X) ∧
    ExpansibleUnif (renyiMix π) := by sorry

end CatalyticLorenzRE
