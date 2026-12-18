-- Prove2me | Theorems.hex_0a.hex_f3.Thm_SelectionBiasReg_theorem_5_14
-- name    : SelectionBiasReg.theorem_5_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:04.59948+00:00
-- url     : https://prove2.me/theorems/0af301f0-85f7-5d57-aef8-a1d4dbb137ae
-- title:
--   Theorem 5.14 — linear IV restrictions give Condition 2 with $R_{IV}(\varepsilon)=c_{iv}^2\rho\varepsilon^2/(4L_{IV}^2C_{\eta,M}^2)$ (corrected: rate function codomain)
-- statement:
--   If Assumption 3 holds uniformly over $\Theta_{IV}\subseteq F_{IV}\times S_{IV}\times D_{IV}\times Q_{IV}$ and $C_{\eta,M}=\sqrt{2M}/\eta+\sqrt M/\eta^2$, then $\Theta_{IV}$ satisfies Condition 2 with rate $R_{IV}(\varepsilon)=c_{iv}^2\rho\varepsilon^2/(4L_{IV}^2C_{\eta,M}^2)$.
--
--   Differences from the source:
--   - correction: Condition 2 with rate $R:\mathbb R_{\ge0}\to(0,1)$ for every $\varepsilon\ge0$ → Condition 2 with $R\ge0$ on $[0,\infty)$ (`Condition2`); reason: under the printed codomain $R_{IV}$ (with $R_{IV}(0)=0$, unbounded) is not an admissible rate and the printed condition is unsatisfiable, so the theorem is false as printed
--   - encoding: a conditional law of $X$ given $(P_\pi,P_{\pi'})=(u,v)$ → Mathlib's `condDistrib`; conditions for a.e. $(u,v)$, with finite conditional second moment; reason: a.e. statements do not depend on the version
--   - encoding: $\lambda_{\min}$, moments, $L_{IV}<\infty$ → Rayleigh-quotient minimum; extended integrals; $L_{IV}$ as an extended supremum required $\ne\infty$; reason: same values for symmetric matrices; no junk integrals
--   - encoding: $R_{IV}$ with division → real division (value $0$ at $L_{IV}=0$ or $M=0$); reason: the claim for $\varepsilon>0$ is unaffected in those cases
--   - encoding: noise distributions with Lebesgue densities → tuples carry the density $q$ and the law $q\cdot\nu$; reason: the standing hypothesis of the paper's conditions; same instances
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Theorem 5.14, p. 40

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_06.hex_51.Def_SelectionBiasReg_Estimation
import Definitions.hex_ff.hex_e8.Def_SelectionBiasReg_Classical
import Definitions.hex_55.hex_56.Def_SelectionBiasReg_IV

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Theorem 5.14 (Instrumental Variables Imply Estimation)** (Kher, Lee, Mehrotra and
Zampetakis, arXiv:2609.38608v1, Theorem 5.14, p. 40; corrected: rate function codomain). Let
`Θ_IV ⊆ F_IV × S_IV × D_IV × Q_IV` with `F_IV` linear. Suppose Assumption 3 holds uniformly over
`Θ_IV` (constants `η ∈ (0, 1]`, `M < ∞`, `ρ > 0`, `c_iv > 0`, and `L_IV := sup_{D ∈ D_IV} E‖X‖₂ < ∞`)
and let `C_{η,M} := √(2M)/η + √M/η²`. Then `Θ_IV` satisfies Condition 2 with rate
`R_IV(ε) := c_iv² ρ ε² / (4 L_IV² C_{η,M}²)`.

**Formalization Note.** Condition 2 is the corrected condition (`R ≥ 0`, see `Condition2`): under
the printed codomain `(0, 1)` the function `R_IV` (with `R_IV(0) = 0` and unbounded) would not be an
admissible rate. `R_IV` is kept exactly as printed (`ivRate`), with real division (value `0` at
`L_IV = 0` or `M = 0`, where the claim for `ε > 0` is unaffected). Assumption 3 is required for
every ordered pair of `Θ_IV` with `X ∼ D` the first tuple's covariate law (`IVAssumption3`). -/
theorem theorem_5_14 {d : ℕ} (S : Set (Rd d → ℝ → ℝ)) (DIV : Set (Measure (Rd d)))
    (Q : Set (ℝ → ℝ)) (Θ : Set (Tuple (Rd d))) (hΘ : Θ ⊆ cartesian (linF d) S DIV Q)
    (hwf : ∀ θ ∈ Θ, θ.WellFormed) (hprob : ∀ μ ∈ DIV, IsProbabilityMeasure μ)
    (η M ρ civ : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (hρ : 0 < ρ) (hc : 0 < civ)
    (hA3 : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, ∀ _ : IsFiniteMeasure θ.D, IVAssumption3 η M ρ civ θ θ')
    (hL : ivL DIV ≠ ⊤) :
    Condition2 Θ (ivRate civ ρ (ivL DIV).toReal η M) := by sorry

end SelectionBiasReg
