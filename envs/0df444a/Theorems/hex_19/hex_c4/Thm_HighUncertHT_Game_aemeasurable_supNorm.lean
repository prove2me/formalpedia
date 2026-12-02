-- Prove2me | Theorems.hex_19.hex_c4.Thm_HighUncertHT_Game_aemeasurable_supNorm
-- name    : HighUncertHT.Game.aemeasurable_supNorm
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:56:53.373933+00:00
-- url     : https://prove2.me/theorems/19c4a916-e04d-5488-83b0-a5a440faed35
-- title:
--   Sup norms of queue/workload combinations are random variables
-- statement:
--   Fix $n\ge1$, an admissible control $a^n$ of the adversary and an admissible scheduling strategy $\beta^n\in\mathbb B^n$, and let $B^n=\beta^n(a^n)$ be the resulting effort path. Write $\hat Q^{\ell n}_s$ and $\hat W^{\ell n}_s$ for the diffusion-scaled queue length and workload of type $\ell$ at time $s$, and for a function $g$ on $[0,\infty)$ write $\|g\|_t=\sup_{s\in[0,t]}|g(s)|$.
--
--   **Claim.** For all real coefficients $c^\ell_q, c^\ell_w$ ($\ell=1,\dots,L$) and every $t\in\mathbb R$, the map
--
--   $$
--   \omega\longmapsto\Big\|\sum_{\ell=1}^L\big(c^\ell_q\,\hat Q^{\ell n}+c^\ell_w\,\hat W^{\ell n}\big)\Big\|_t\in[0,\infty]
--   $$
--
--   is (almost everywhere) measurable with respect to the law of the control.
--
--   This covers the random variables $\|\hat Q^{\ell n}-\mu^\ell\hat W^{\ell n}\|_t$, $\|\hat Q^{tot,n}\|_t$, $\|\hat W^{tot,n}\|_t$ and $\|\sum_{\ell\ge2}\hat W^{\ell n}\|_t$ whose expectations and tail probabilities are estimated in Lemmas 3–5 and combined in the proof of Theorem 1. A supremum over the uncountable interval $[0,t]$ is not automatically measurable; here it reduces to a countable supremum because the paths are right-continuous.
--
--   **Formalization Note** The sup norm is computed in $[0,\infty]$ (`supNorm`), the law is the Ionescu–Tulcea measure of the control (`AdversaryControl.law`), and the statement is `AEMeasurable` with respect to it.
-- source:
--   Atar, Castiel, Shadmi, Scheduling in the High-Uncertainty Heavy Traffic Regime, arXiv:2204.05733v1, §2.1, pp. 5–8 (definitions (1)–(3), (8)–(13)); used implicitly in Lemmas 3–5 (p. 17) and the proof of Theorem 1 (§4.1, pp. 18–19), where expectations and probabilities of $\|\hat Q^{\ell n}-\mu^\ell\hat W^{\ell n}\|_{t}$, $\|\hat W^{tot,n}\|_t$, $\|\hat Q^{tot,n}\|_t$ are taken

import Mathlib
import Definitions.hex_77.hex_69.Def_HighUncertHT_Game_Setting
import Definitions.hex_bd.hex_49.Def_HighUncertHT_Game_System
import Definitions.hex_58.hex_91.Def_HighUncertHT_Game_Strategy
import Definitions.hex_b7.hex_8d.Def_HighUncertHT_Game_Control

namespace HighUncertHT.Game

open MeasureTheory

/-- For an admissible strategy and an admissible control, the sup norm on `[0, t]` of any fixed
linear combination of the scaled queue lengths and scaled workloads is an almost everywhere
measurable random variable. -/
theorem aemeasurable_supNorm {L : ℕ} (S : Setting L) (n : ℕ) (hn : 1 ≤ n)
    (f : AdversaryControl S n) (β : ControlPath L → EffortPath L)
    (hβ : β ∈ admissibleStrategies S n) (cq cw : Fin L → ℝ) (t : ℝ) :
    AEMeasurable (fun ω => supNorm (fun s => ∑ ℓ,
      (cq ℓ * scaledQueue n (f.ctrlPath ω) (β (f.ctrlPath ω)) s ℓ +
        cw ℓ * scaledWorkload n (f.ctrlPath ω) (β (f.ctrlPath ω)) s ℓ)) t) f.law := by sorry

end HighUncertHT.Game
