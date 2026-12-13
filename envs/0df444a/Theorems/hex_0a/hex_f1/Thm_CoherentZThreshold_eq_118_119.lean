-- Prove2me | Theorems.hex_0a.hex_f1.Thm_CoherentZThreshold_eq_118_119
-- name    : CoherentZThreshold.eq_118_119
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:29.499616+00:00
-- url     : https://prove2.me/theorems/0af1e1b3-75e4-57e6-9147-cb813ec78049
-- title:
--   Eqs. (118)–(119): $\|I^\mu_j\|_A\le1$ and $\|w^{\alpha|\mu}_\gamma\|_A\le\delta^{|\gamma|}$
-- statement:
--   Fix a CSS code and angles $\theta\in(-\pi/4,\pi/4)^n$. Then $\|I^\mu_j\|_A\le1$ for every $\mu$ and every qubit $j$ (118), and for every $\alpha,\mu$ and every set of data qubits $\gamma$ (in particular every polymer)
--   $$\|w^{\alpha|\mu}_\gamma\|_A\le\prod_{j\in\gamma}|\tan(2\theta_j)|\,\|I^\mu_j\|_A\le\delta^{|\gamma|}\quad(119).$$
--
--   Differences from the source:
--   - encoding: a CSS code of Sec. II B with fixed logical matrices $O_X,O_Z$ → `CSSCode n mX mZ k`, bundling $H_X,H_Z,O_X,O_Z$ with full row rank, $H_ZH_X^\top=0$, (5) and (7)–(9); reason: the standing assumptions of Sec. II B as structure fields; the same codes
--   - generalization: (119) for polymers $\gamma$ → for every finite $\gamma\subseteq[n]$; reason: the activity (115) is defined by the same product for any $\gamma$; the polymer case is a specialization
-- source:
--   Tamiya, Koashi, Proof of a positive coherent-error threshold for topological quantum codes, arXiv:2609.20708v1, Eqs. (118)–(119), p. 13

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology

namespace CoherentZThreshold

/-- **Eqs. (118)–(119)** (pp. 13–14). `‖I^µ_j‖_A ≤ 1` for every `µ, j`, and for every set of data
qubits `γ` (in particular every polymer)
`‖w^{α|µ}_γ‖_A ≤ ∏_{j ∈ γ} |tan(2θ_j)| ‖I^µ_j‖_A ≤ δ^{|γ|}`. -/
theorem eq_118_119 {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (hθ : ∀ j, |θ j| < Real.pi / 4) :
    (∀ (μ : F2Vec k) (j : Fin n), fourierOneNorm (fun x => (Iind C μ j x : ℂ)) ≤ 1) ∧
    (∀ (α μ : F2Vec k) (γ : Finset (Fin n)),
      fourierOneNorm (activity C θ α μ γ) ≤
          ∏ j ∈ γ, |Real.tan (2 * θ j)| * fourierOneNorm (fun x => (Iind C μ j x : ℂ)) ∧
        ∏ j ∈ γ, |Real.tan (2 * θ j)| * fourierOneNorm (fun x => (Iind C μ j x : ℂ)) ≤
          deltaMax θ ^ γ.card) := by sorry

end CoherentZThreshold
