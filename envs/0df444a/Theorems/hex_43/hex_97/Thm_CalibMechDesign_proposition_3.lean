-- Prove2me | Theorems.hex_43.hex_97.Thm_CalibMechDesign_proposition_3
-- name    : CalibMechDesign.proposition_3
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:53:38.67179+00:00
-- url     : https://prove2.me/theorems/4397c376-280c-5717-8ea1-a3267f764af7
-- title:
--   Proposition 3 — state-dependent type ranking: when full transparency is optimal (corrected: 0 < µ0 < 1 for 'not optimal')
-- statement:
--   Two states $\Omega=\{\omega_1,\omega_2\}$, $u(q,\theta,\omega_2)=q\theta$, $u(q,\theta,\omega_1)=q(c-b\theta)$ with $c\in\mathbb R$, $b>0$, beliefs $\mu=\Pr(\omega_2)$, $\hat\mu=b/(1+b)$, and the other assumptions of Section 4.1 ($w$ arbitrary, deterministic mechanisms). Let $W(\mu)$ be the designer's value (program (8)) and $\operatorname{cav}W(\mu_0)$ its concavification at the prior (the optimal value over deterministic two-stage mechanisms). If $(1-\hat\mu)W(0)+\hat\mu W(1)\ge W(\hat\mu)$, full transparency is optimal: $(1-\mu_0)W(0)+\mu_0W(1)=\operatorname{cav}W(\mu_0)$. Otherwise: full transparency is not optimal when $0<\mu_0<1$; if $\mu_0<\hat\mu$, it is optimal to split $\mu_0$ to $0$ and $\hat\mu$; if $\mu_0>\hat\mu$, it is optimal to split $\mu_0$ to $\hat\mu$ and $1$. In particular, if $W(\hat\mu)>\max\{W(0),W(1)\}$ and $0<\mu_0<1$, full transparency is not optimal.
--
--   Differences from the source:
--   - correction: Otherwise, full transparency is not optimal; in particular, if W(µ̂) > max{W(0),W(1)}, full transparency is not optimal (any µ0) → both 'not optimal' clauses require 0 < µ0 < 1; the split clauses and the first clause hold for every µ0 ∈ [0,1]; reason: at µ0 ∈ {0,1} every Bayes-plausible experiment is degenerate, so full transparency coincides with no disclosure and attains cav W(µ0) = W(µ0); counterexample: µ0 = 0 in any instance with W(µ̂) > max{W(0),W(1)}, where the printed 'not optimal' is false; the correction excludes exactly µ0 ∈ {0,1}
--   - reading: 'optimal' experiment / split → value equal to cav W(µ0), the supremum of Σ_k λ_k W(p_k) over finite splits with Σ_k λ_k p_k = µ0; reason: PDF 14–15 and 22: the optimal experiment is read from the concavification of W; finite splits give the same value as arbitrary experiments (Jensen for the concave majorant)
--   - encoding: W(µ) real valued → W(µ) ∈ [0,⊤] as an EReal supremum; affine combinations with nonnegative real coefficients; reason: W is a supremum that the hypotheses do not bound; the null mechanism gives W ≥ 0, so no ⊤ − ⊤ arises
--   - encoding: lotteries/expectations → deterministic menus measurable with integrable payoff (program (8)); reason: definedness of the objective
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, arXiv:2512.17858v2, Proposition 3, p. 22 (PDF 23)

import Mathlib
import Definitions.hex_17.hex_19.Def_CalibMechDesign_Screening

namespace CalibMechDesign

open Set

/-- **Proposition 3** (State-dependent type ranking; Doval and Smolin, Calibrated Mechanism Design,
arXiv:2512.17858v2, Proposition 3, p. 22 (PDF 23); corrected: `0 < µ0 < 1` for the "not optimal"
clauses). Let `Ω = {ω₁, ω₂}`, `u(q,θ,ω₂) = qθ`, `u(q,θ,ω₁) = q(c − bθ)` with `c ∈ ℝ`, `b > 0`,
beliefs `µ = Pr(ω₂)`, `µ̂ = b/(1+b)`, and `W` the designer's value (program (8)). If
`(1−µ̂)W(0) + µ̂W(1) ≥ W(µ̂)`, full transparency is optimal. Otherwise, full transparency is not
optimal (when `0 < µ0 < 1`): if `µ0 < µ̂`, it is optimal to split `µ0` to `0` and `µ̂`; if
`µ0 > µ̂`, it is optimal to split `µ0` to `µ̂` and `1`. In particular, if
`W(µ̂) > max{W(0), W(1)}`, then full transparency is not optimal (when `0 < µ0 < 1`).

**Formalization Note.** "Optimal" is with respect to the designer's value over deterministic
two-stage mechanisms, the concavification `cav W(µ0)` (over finite Bayes-plausible splits, which
give the same value as arbitrary experiments). Full transparency has value
`(1−µ0)W(0) + µ0 W(1)`. Values are in `EReal` (`W ≥ 0`). At `µ0 ∈ {0,1}` the only Bayes-plausible
experiment is no disclosure, which coincides with full transparency, so "not optimal" fails there;
the correction excludes exactly these two priors. -/
theorem proposition_3 (θl θh qbar : ℝ) (F : MeasureTheory.Measure ℝ) (dens : ℝ → ℝ)
    (c b p0 : ℝ) (w : ℝ → ℝ → Fin 2 → ℝ) (hb : 0 < b)
    (hP : (twoStateScreening θl θh qbar F dens c b p0 w).Standing) :
    let P := twoStateScreening θl θh qbar F dens c b p0 w
    let μhat : ℝ := b / (1 + b)
    let full : EReal := ((1 - p0 : ℝ) : EReal) * P.W2 0 + ((p0 : ℝ) : EReal) * P.W2 1
    (P.W2 μhat ≤ ((1 - μhat : ℝ) : EReal) * P.W2 0 + ((μhat : ℝ) : EReal) * P.W2 1 →
        full = cavAt P.W2 p0) ∧
      (((1 - μhat : ℝ) : EReal) * P.W2 0 + ((μhat : ℝ) : EReal) * P.W2 1 < P.W2 μhat →
        (0 < p0 → p0 < 1 → full < cavAt P.W2 p0) ∧
        (p0 < μhat → (((μhat - p0) / μhat : ℝ) : EReal) * P.W2 0 +
            ((p0 / μhat : ℝ) : EReal) * P.W2 μhat = cavAt P.W2 p0) ∧
        (μhat < p0 → (((1 - p0) / (1 - μhat) : ℝ) : EReal) * P.W2 μhat +
            (((p0 - μhat) / (1 - μhat) : ℝ) : EReal) * P.W2 1 = cavAt P.W2 p0)) ∧
      (max (P.W2 0) (P.W2 1) < P.W2 μhat → 0 < p0 → p0 < 1 → full < cavAt P.W2 p0) := by sorry

end CalibMechDesign
