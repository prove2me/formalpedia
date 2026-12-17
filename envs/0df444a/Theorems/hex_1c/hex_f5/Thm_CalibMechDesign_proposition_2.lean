-- Prove2me | Theorems.hex_1c.hex_f5.Thm_CalibMechDesign_proposition_2
-- name    : CalibMechDesign.proposition_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:53:11.455904+00:00
-- url     : https://prove2.me/theorems/1cf5bf94-2e45-5257-9e5e-b47262a467e5
-- title:
--   Proposition 2 — with state-independent type ranking, φD_full is optimal among deterministic mechanisms
-- statement:
--   In the single-dimensional screening problem of Section 4.1 (types $\Theta=[\underline\theta,\overline\theta]$ with a full-support density, independent of $\omega$; $A=[0,\bar q]\times\mathbb R$; quasilinear payoffs; outside option $(0,0)$ worth $0$; equi-Lipschitz $u$) with state-independent type ranking ($u(\cdot,\cdot,\omega)$ supermodular in $(q,\theta)$ for every $\omega$), and any designer payoff $w$: (i) the designer's optimal payoff over deterministic incentive compatible and individually rational calibrated mechanisms equals $\sum_\omega\mu_0(\omega)W(\delta_\omega)$, the expected value of the state-by-state optimal deterministic mechanisms under common knowledge of the state (as suprema); (ii) every $\varphi^D_{\rm full}$ — a deterministic mechanism such that for every $(\omega,\varepsilon)$, $\varphi^D_{\rm full}(\cdot,\omega,\varepsilon)$ is optimal in program (8) at $\delta_\omega$ — is an IC and IR calibrated mechanism, and the designer can do no better than choosing $\varphi^D_{\rm full}$ among deterministic calibrated mechanisms.
--
--   Differences from the source:
--   - generalization: the designer can do no better than choosing φD_full among deterministic mechanisms → clause (i): W^D_cal = Σ_ω µ0(ω) W(δ_ω) as EReal suprema, plus clause (ii): every φD_full is calibrated IC/IR and optimal among deterministic calibrated mechanisms; reason: φD_full presupposes that the state-wise optima exist, which the hypotheses (w arbitrary) do not guarantee; clause (i) holds without attainment and clause (ii) is the printed statement whenever φD_full exists
--   - reading: deterministic mechanisms; φD_full(·,ω,·) the optimal deterministic mechanism when the state ω is common knowledge → mechanisms whose q-lottery is a Dirac mass for every (θ,ω,ε); for every (ω,ε), φD_full(·,ω,ε) is feasible in program (8) at δ_ω and attains W(δ_ω); reason: Section 4.1 restricts to mechanisms that do not randomize beyond Ω × [0,1] (PDF 20)
--   - reading: Sections 2–3's calibrated framework 'extends at the cost of more notation' to Θ = [θ,θ̄], A = [0,q̄] × ℝ (footnote 21) → the calibrated signal is the whole menu θ ↦ (ξ,t)(θ,ω,ε) on Θ (product σ-algebra); IC and IR for all θ, θ' ∈ Θ and almost every signal, with a posterior map; reason: footnote 21; same conditioning convention as Theorem 2
--   - encoding: lotteries over A = [0,q̄] × ℝ → a lottery ξ over q and the expected transfer t; reason: quasilinear payoffs depend only on these (footnote 26); averaging the transfer lottery coarsens the signal and preserves every constraint and payoff
--   - encoding: expectations and optimal values → mechanisms measurable with integrable payoffs; optimal values as sSup in EReal (each value set contains the null mechanism, value 0); reason: makes every expectation in the paper defined; no supremum changes
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, arXiv:2512.17858v2, Proposition 2, p. 20 (PDF 21)

import Mathlib
import Definitions.hex_17.hex_19.Def_CalibMechDesign_Screening

namespace CalibMechDesign

/-- **Proposition 2** (State-independent type ranking; Doval and Smolin, Calibrated Mechanism
Design, arXiv:2512.17858v2, Proposition 2, p. 20 (PDF 21)). In a single-dimensional screening
problem with state-independent type ranking, the designer can do no better than choosing
`φD_full` among deterministic mechanisms.

Formally, under the standing assumptions of Section 4.1 and supermodularity of `u(·,·,ω)` in
`(q,θ)` for every `ω`: (i) the optimal deterministic calibrated payoff equals
`Σ_ω µ0(ω) W(δ_ω)`, the expected value of the state-by-state optimal deterministic mechanisms
under common knowledge of the state (as suprema, whether or not they are attained); (ii) every
`φD_full` (a deterministic mechanism that is, for every `(ω,ε)`, optimal in program (8) at
`δ_ω`) is an IC and IR calibrated mechanism, and no deterministic IC and IR calibrated mechanism
gives the designer a higher payoff.

**Formalization Note.** `W(µ)` is the supremum (in `EReal`) of program (8); calibrated IC and IR
are for almost every signal of the calibrated information structure (the whole menu); payoffs
integrable; `w` arbitrary. Clause (i) is the existence-free form of the statement: the paper's
`φD_full` presupposes that state-wise optima exist, which its hypotheses do not guarantee. -/
theorem proposition_2 {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : Screening Ω)
    (hP : P.Standing) (hsm : P.SupermodularU) :
    P.WDcal = ∑ ω, ((P.μ0 ω : ℝ) : EReal) * P.W (Pi.single ω 1) ∧
      ∀ q t : ℝ → Ω → unitInterval → ℝ, P.IsPhiDFull q t →
        ((SMech.ofDet q t).Admissible P ∧ P.CalibICIR (SMech.ofDet q t)) ∧
          ∀ m : SMech Ω, m.Admissible P → m.IsDet → P.CalibICIR m →
            P.value m ≤ P.value (SMech.ofDet q t) := by sorry

end CalibMechDesign
