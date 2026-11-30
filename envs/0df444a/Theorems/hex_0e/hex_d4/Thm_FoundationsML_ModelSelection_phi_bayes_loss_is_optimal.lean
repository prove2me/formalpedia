-- Prove2me | Theorems.hex_0e.hex_d4.Thm_FoundationsML_ModelSelection_phi_bayes_loss_is_optimal
-- name    : FoundationsML.ModelSelection.phi_bayes_loss_is_optimal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:21:09.967706+00:00
-- url     : https://prove2.me/theorems/0ed4aac8-8117-4e37-aa54-2a406261a11e
-- title:
--   $\mathcal L^*_\Phi=\mathcal L_\Phi(h^*_\Phi)\le\mathcal L_\Phi(h)$ for a measurable $\Phi$-Bayes solution
-- statement:
--   The $\Phi$-Bayes solution has the smallest expected $\Phi$-loss (Section 4.7).
--
--   Let $D_{\mathcal X}$ be a probability distribution on $\mathcal X$ and let $\eta:\mathcal X\to(0,1)$ be measurable. Let $\Phi:\mathbb R\to\mathbb R$ be convex and non-decreasing with $1_{u\le0}\le\Phi(-u)$ for all $u$, as in Section 4.7. Assume that for each $t\in(0,1)$ the function $u\mapsto t\Phi(-u)+(1-t)\Phi(u)$ attains its minimum. Write $L_\Phi(x,u)=\eta(x)\Phi(-u)+(1-\eta(x))\Phi(u)$ and $\mathcal L_\Phi(h)=\mathbb E_{x\sim D_{\mathcal X}}[L_\Phi(x,h(x))]$. Then there is a measurable $h^*_\Phi:\mathcal X\to\mathbb R$ such that:
--
--   1. $L_\Phi(x,h^*_\Phi(x))\le L_\Phi(x,u)$ for all $x$ and $u$;
--   2. for every $h$ whose $\Phi$-loss $x\mapsto L_\Phi(x,h(x))$ is integrable, the $\Phi$-loss of $h^*_\Phi$ is integrable and $$\mathcal L^*_\Phi=\mathcal L_\Phi(h^*_\Phi)\ \le\ \mathcal L_\Phi(h).$$
--
--   Thus the quantity $\mathcal L^*_\Phi$ defined in Section 4.7 through the Bayes solution $h^*_\Phi$ is the infimum of the expected $\Phi$-loss over all scoring functions with finite $\Phi$-loss. This is the sense in which $\mathcal L_\Phi(h)-\mathcal L^*_\Phi\ge0$ is the excess $\Phi$-loss in Theorem 4.7.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, definitions of h*_Phi and L*_Phi (p. 75) and Eq. (4.10)

import Mathlib
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- `L*_Φ` is the optimal Φ-loss (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine
Learning*, 2nd ed., 2018, Section 4.7, p. 75): for convex non-decreasing `Φ` with
`1_{u≤0} ≤ Φ(−u)`, measurable `η` with values in `(0,1)`, and pointwise minimizers existing,
there is a measurable Φ-Bayes solution `h*_Φ` whose expected Φ-loss is finite and satisfies
`L_Φ(h*_Φ) ≤ L_Φ(h)` for every `h` with integrable Φ-loss; so `L*_Φ = inf_h L_Φ(h)`. -/
theorem phi_bayes_loss_is_optimal {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (η : X → ℝ) (hη_meas : Measurable η) (hη : ∀ x, η x ∈ Set.Ioo (0 : ℝ) 1)
    (Φ : ℝ → ℝ) (hΦ : ConvexOn ℝ Set.univ Φ) (hmono : Monotone Φ)
    (hΦ01 : ∀ u, (if u ≤ 0 then (1 : ℝ) else 0) ≤ Φ (-u))
    (hex : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ u : ℝ, ∀ v : ℝ,
      t * Φ (-u) + (1 - t) * Φ u ≤ t * Φ (-v) + (1 - t) * Φ v) :
    ∃ g : X → ℝ, Measurable g ∧
      (∀ x u, PhiLossPointwise η Φ x (g x) ≤ PhiLossPointwise η Φ x u) ∧
      ∀ h : X → ℝ, Integrable (fun x => PhiLossPointwise η Φ x (h x)) DX →
        Integrable (fun x => PhiLossPointwise η Φ x (g x)) DX ∧
          ExpectedPhiLoss DX η Φ g ≤ ExpectedPhiLoss DX η Φ h := by sorry

end FoundationsML.ModelSelection
