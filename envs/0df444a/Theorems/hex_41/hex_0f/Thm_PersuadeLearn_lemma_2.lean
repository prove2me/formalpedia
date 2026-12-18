-- Prove2me | Theorems.hex_41.hex_0f.Thm_PersuadeLearn_lemma_2
-- name    : PersuadeLearn.lemma_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:56:08.815489+00:00
-- url     : https://prove2.me/theorems/410f227c-6656-5839-a441-fe28d0606e58
-- title:
--   Lemma 2 (corrected: martingale "if" direction concludes preservation on supp X_t) — binary test for Blackwell preservation
-- statement:
--   *Kernel part.* A probability kernel $\sigma$ is Blackwell order preserving iff for every binary-supported $\mu=\alpha\delta_{y'}+(1-\alpha)\delta_{y''}$ with mean $y$, $\sigma(y)=\sigma\circ\delta_{\bar\mu}\preceq_B\sigma\circ\mu$.
--
--   *Martingale part.* (i) If the martingale is Blackwell order preserving, then for every $t\le T-1$ some version of $\sigma_t$ satisfies this binary condition for every binary $\mu$ whose support and mean lie in the support of $X_t$. (ii) If $\sigma_t$ satisfies the binary condition for every binary $\mu$ whose support and mean lie in the support of $X_t$, then $\sigma_t$ preserves $\preceq_B$ between probability measures supported in the support of $X_t$.
--
--   Differences from the source:
--   - correction: martingale part, "if": the binary condition on supp X_t implies that the martingale is Blackwell order preserving → the binary condition on supp X_t implies that σ_t preserves ⪯_B between probability measures supported in supp X_t; reason: the printed claim is false: X_t on {0.2, 0.5}, σ_t(0.2) = 0.8δ_0 + 0.2δ_1, σ_t(0.5) = δ_{0.5} satisfies the condition vacuously, but every version has σ(0) = δ_0 and δ_{0.2} ⪯_B 0.6δ_0 + 0.4δ_{0.5} would force σ(0.2) ⪯_B 0.6δ_0 + 0.4δ_{0.5}, false since σ(0.2) charges 1; the Choquet argument of the proof (p. 32) restricted to supp X_t gives the revised claim
--   - reading: martingale part, "only if": σ_t satisfies the binary condition on supp X_t → some version of σ_t (a.e. equal under the law of X_t) satisfies it; reason: σ_t is only determined a.e. (p. 9, footnote 6)
--   - encoding: support of X_t; binary supported µ → closed support of the law of X_t; αδ_{y'} + (1 − α)δ_{y''} with α ∈ [0,1] and its mean y; reason: same objects
-- source:
--   Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, arXiv:2407.13964v1, Lemma 2, p. 11 (PDF 11); proof p. 32

import Mathlib
import Definitions.hex_ee.hex_84.Def_PersuadeLearn_BlackwellPreserving

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

/-- Lemma 2 (arXiv:2407.13964v1, Lemma 2, p. 11 (PDF 11); proof p. 32), with the martingale part
corrected.

*Kernel part (as printed).* A probability kernel `σ` is Blackwell order preserving iff for every
binary-supported `μ = α δ_{y'} + (1 − α) δ_{y''}` with mean `y = μ̄` one has
`σ ∘ δ_{μ̄} = σ(y) ⪯_B σ ∘ μ`.

*Martingale part (corrected).* (i) If the martingale is Blackwell order preserving, then for every
`t ≤ T − 1` some version of `σ_t` satisfies the binary condition on every binary `μ` whose
support and mean lie in the support of `X_t`. (ii) If `σ_t` satisfies the binary condition on
every binary `μ` whose support and mean lie in the support of `X_t`, then `σ_t` preserves
`⪯_B` between probability measures supported in the support of `X_t`.

**Formalization Note.** The printed "if" direction of the martingale part ("then the martingale
is Blackwell preserving") is false under Definition 1 with footnote 6: with `X_t` on
`{0.2, 0.5}`, `σ_t(0.2) = 0.8 δ_0 + 0.2 δ_1`, `σ_t(0.5) = δ_{0.5}`, the binary condition
holds vacuously, but every version has `σ(0) = δ_0` and `δ_{0.2} ⪯_B 0.6 δ_0 + 0.4 δ_{0.5}`
would force `σ(0.2) ⪯_B 0.6 δ_0 + 0.4 δ_{0.5}`, which fails since `σ(0.2)` charges `1`.
Statement (ii) is what the Choquet argument of the proof gives when restricted to
`supp X_t`. The "support of `X_t`" is the closed support of its law `lawX μ₁ σ t`. -/
theorem lemma_2 (μ₁ : Measure Belief) [IsProbabilityMeasure μ₁] (σ : ℕ → Kernel Belief Belief)
    [∀ t, IsMarkovKernel (σ t)] (T : ℕ∞) (hσ : IsMartingaleKernels T σ) :
    (∀ κ : Kernel Belief Belief, IsProbKernel κ →
      (IsBlackwellPreserving κ ↔
        ∀ (y' y y'' : Belief) (α : ℝ), 0 ≤ α → α ≤ 1 → (y : ℝ) = α * y' + (1 - α) * y'' →
          BlackwellLE (κ y)
            ((ENNReal.ofReal α • Measure.dirac y' +
              ENNReal.ofReal (1 - α) • Measure.dirac y'').bind κ))) ∧
    (IsBlackwellPreservingMartingale μ₁ σ T →
      ∀ t, 1 ≤ t → ((t + 1 : ℕ) : ℕ∞) ≤ T →
        ∃ σ' : Kernel Belief Belief, IsProbKernel σ' ∧ (∀ᵐ x ∂(lawX μ₁ σ t), σ' x = σ t x) ∧
          ∀ (y' y y'' : Belief) (α : ℝ), y' ∈ measSupport (lawX μ₁ σ t) →
            y ∈ measSupport (lawX μ₁ σ t) → y'' ∈ measSupport (lawX μ₁ σ t) →
            0 ≤ α → α ≤ 1 → (y : ℝ) = α * y' + (1 - α) * y'' →
            BlackwellLE (σ' y)
              ((ENNReal.ofReal α • Measure.dirac y' +
                ENNReal.ofReal (1 - α) • Measure.dirac y'').bind σ')) ∧
    (∀ t, 1 ≤ t → ((t + 1 : ℕ) : ℕ∞) ≤ T →
      (∀ (y' y y'' : Belief) (α : ℝ), y' ∈ measSupport (lawX μ₁ σ t) →
          y ∈ measSupport (lawX μ₁ σ t) → y'' ∈ measSupport (lawX μ₁ σ t) →
          0 ≤ α → α ≤ 1 → (y : ℝ) = α * y' + (1 - α) * y'' →
          BlackwellLE (σ t y)
            ((ENNReal.ofReal α • Measure.dirac y' +
              ENNReal.ofReal (1 - α) • Measure.dirac y'').bind (σ t))) →
      ∀ μ ν : Measure Belief, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        μ (measSupport (lawX μ₁ σ t))ᶜ = 0 → ν (measSupport (lawX μ₁ σ t))ᶜ = 0 →
        BlackwellLE μ ν → BlackwellLE (μ.bind (σ t)) (ν.bind (σ t))) := by sorry

end PersuadeLearn
