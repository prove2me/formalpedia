-- Prove2me | Theorems.hex_04.hex_ff.Thm_FoundationsML_ModelSelection_phi_zero_le_phi_loss_of_disagreement
-- name    : FoundationsML.ModelSelection.phi_zero_le_phi_loss_of_disagreement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:46:35.513724+00:00
-- url     : https://prove2.me/theorems/04ff6226-a8f6-4271-99f3-431ee8e0c00c
-- title:
--   $\Phi(0)\le L_\Phi(x,h(x))$ when $h(x)h^*(x)\le0$ (proof of Theorem 4.7)
-- statement:
--   On the region where a scoring function disagrees with the Bayes scoring function, the pointwise $\Phi$-loss is at least $\Phi(0)$ (proof of Theorem 4.7).
--
--   Let $\Phi:\mathbb R\to\mathbb R$ be convex and non-decreasing, let $x$ be a point with $\eta(x)\in[0,1]$, let $h^*(x)=\eta(x)-\frac12$ be the Bayes scoring function, and let $u=h(x)$ be a score with $u\,h^*(x)\le0$. Then
--   $$\Phi(0)\le\Phi\big(-2h^*(x)\,u\big)\le L_\Phi(x,u)=\eta(x)\Phi(-u)+(1-\eta(x))\Phi(u);$$
--   in particular $\Phi(0)\le L_\Phi(x,u)$.
--
--   In the proof of Theorem 4.7 this is applied inside the expectation over the disagreement event $\{h(x)h^*(x)\le0\}$: it replaces $\Phi(0)-L_\Phi(x,h^*_\Phi(x))$ by the excess pointwise loss $L_\Phi(x,h(x))-L_\Phi(x,h^*_\Phi(x))$, which is what makes the final bound depend on the excess $\Phi$-loss $\mathcal L_\Phi(h)-\mathcal L^*_\Phi$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, proof of Theorem 4.7, p. 77, steps marked '(Phi non-decreasing)' and '(convexity ineq. (4.12))'

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise

namespace FoundationsML.ModelSelection

/-- The "(Φ non-decreasing)" and "(convexity ineq. (4.12))" steps in the proof of Theorem 4.7
(Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, p. 77): for a
convex non-decreasing `Φ`, on the disagreement region `h(x) h*(x) ≤ 0` one has
`Φ(0) ≤ Φ(−2 h*(x) h(x)) ≤ L_Φ(x, h(x))`. -/
theorem phi_zero_le_phi_loss_of_disagreement {X : Type*} (η : X → ℝ) (Φ : ℝ → ℝ) (hΦconv : ConvexOn ℝ Set.univ Φ)
    (hΦmono : Monotone Φ) (x : X) (hη : η x ∈ Set.Icc (0 : ℝ) 1) (u : ℝ)
    (hdis : u * BayesScore η x ≤ 0) :
    Φ 0 ≤ PhiLossPointwise η Φ x u := by sorry

end FoundationsML.ModelSelection
