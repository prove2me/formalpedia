-- Prove2me | Theorems.hex_0e.hex_51.Thm_TomamichelThesis_AEP_lemma_6_3
-- name    : TomamichelThesis.AEP.lemma_6_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:34:33.108059+00:00
-- url     : https://prove2.me/theorems/0e51a4ad-e36b-5fd6-a28c-2fd8448a2063
-- title:
--   Lemma 6.3 — $S_\alpha(\rho\|\sigma)>S(\rho\|\sigma)-4(\alpha-1)(\log\upsilon)^2$ for $1<\alpha<1+\log3/(4\log\upsilon)$
-- statement:
--   Let $\rho\in\mathcal S_=(\mathcal H)$, $\sigma\in\mathcal P(\mathcal H)$ and $1<\alpha<1+\frac{\log3}{4\log\upsilon}$, where $\upsilon=\Upsilon(\rho\|\sigma)$. Then $S_\alpha(\rho\|\sigma)>S(\rho\|\sigma)-4(\alpha-1)(\log\upsilon)^2$ (strict).
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert space H, operators L(H), P(H), S=(H), S≤(H) → Matrix ι ι ℂ over a finite index type ι; P(H) = PosSemidef; S=(H) = IsNormalized (PSD, trace 1); S≤(H) = IsSubnormalized (PSD, 0 < tr ≤ 1); reason: Lean convention for finite-dimensional systems; same instances
--   - encoding: S(A‖B) = tr A(log B − log A) (thesis sign, minus the conventional relative entropy), binary log → relEnt / renyi / relMin defined with the thesis sign and Real.logb 2; reason: the thesis convention (6.8)-(6.10), restated literally; no change of instance
--   - encoding: entropies with values in [−∞, +∞] (S_α = −∞ when the limit of Def. 6.1 diverges) → EReal-valued entropies; relEnt and renyi (α > 1) are ⊥ when supp ρ ⊄ supp σ, log₂ 0 = ⊥; reason: the values of the limits of Definition 6.1 (p. 93, p. 96 case (1)); same instances
--   - encoding: 1 < α < 1 + log 3/(4 log υ) → 1 < α and (α − 1)·(4·log υ) < log 3 in EReal; reason: for finite υ, log υ > 0 (υ > 1 for normalized ρ) and the two are equivalent; for υ = +∞ both ranges are empty (log 3/(4·∞) = 0)
-- source:
--   arXiv:1203.2142v2, Lemma 6.3, p. 98

import Mathlib
import Definitions.hex_ee.hex_70.Def_TomamichelThesis_AEP_Basic
import Definitions.hex_d6.hex_76.Def_TomamichelThesis_AEP_Entropies

set_option autoImplicit false

open Matrix ComplexOrder Filter Topology

namespace TomamichelThesis.AEP

/-- **Lemma 6.3** (Tomamichel, arXiv:1203.2142v2, p. 98, PDF 104). Let `ρ ∈ S=(H)`,
`σ ∈ P(H)` and `1 < α < 1 + log 3/(4 log υ)`, where `υ = Υ(ρ‖σ)`. Then
`S_α(ρ‖σ) > S(ρ‖σ) − 4(α − 1)(log υ)²`.

The upper bound on `α` is written `(α − 1) · 4 log υ < log 3` (in `EReal`): for finite `υ`
(then `log υ > 0`) this is `α < 1 + log 3/(4 log υ)`; for `υ = +∞` the range is empty, as
`log 3/(4 log υ) = 0` in the source. -/
theorem lemma_6_3 {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) (hρ : TomamichelThesis.PurDist.IsNormalized ρ) (hσ : σ.PosSemidef)
    (α : ℝ) (hα1 : 1 < α)
    (hα2 : (((α - 1 : ℝ)) : EReal) * (((4 : ℝ) : EReal) * logE (upsilon ρ σ)) <
      ((Real.logb 2 3 : ℝ) : EReal)) :
    relEnt ρ σ - (((4 * (α - 1) : ℝ)) : EReal) * (logE (upsilon ρ σ) * logE (upsilon ρ σ)) <
      renyi α ρ σ := by sorry

end TomamichelThesis.AEP
