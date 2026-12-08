-- Prove2me | Theorems.hex_0d.hex_8b.Thm_MeasSmoothPA_corollary_7
-- name    : MeasSmoothPA.corollary_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:59:26.02806+00:00
-- url     : https://prove2.me/theorems/0d8b60f3-17cd-5d77-a0bb-4dd17fd4be7a
-- title:
--   Corollary 7 — $D_2^{\varepsilon,\mathbb M}$ as the logarithm of either semidefinite program of (62)
-- statement:
--   **Corollary 7.** For any quantum state $\rho$, any $\sigma\ge0$, and any $\varepsilon\in[0,1)$, the measured smooth collision divergence equals the optimal value of a semidefinite program:
--   $$D_2^{\varepsilon,\mathbb M}(\rho\|\sigma)=\log\sup_{B,C,t}\Big\{2\operatorname{Tr}B\rho-2\varepsilon t-\operatorname{Tr}C\sigma\ \Big|\ B,C\ge0,\ B\le t\mathbb 1,\ \begin{pmatrix}C&B\\B&\mathbb 1\end{pmatrix}\ge0\Big\}$$
--   $$=\log\inf_{Z,T,R}\Big\{\operatorname{Tr}T\ \Big|\ T\ge0,\ Z\in\mathbb C^{d\times d},\ \operatorname{Re}(Z)=R,\ R\le\rho,\ \operatorname{Tr}(\rho-R)\le\varepsilon,\ \begin{pmatrix}\sigma&Z\\Z^\dagger&T\end{pmatrix}\ge0\Big\},\tag{62}$$
--   where $\mathbb C^{d\times d}$ is the set of complex matrices of the dimension of $\rho$ and $\sigma$, and $\operatorname{Re}(Z)=\frac12(Z+Z^\dagger)$.
--
--   **Formalization Note** Block matrices are `Matrix.fromBlocks`; $t\in\mathbb R$. The supremum is taken over the objective values truncated at $0$ in $[0,\infty]$; since $B=C=0$, $t=0$ is feasible with value $0$, the supremum is unchanged. The infimum is in $[0,\infty]$ ($+\infty$ if infeasible).
--
--   Differences from the source:
--   - encoding: log and exp to the same, otherwise arbitrary, base → natural logarithm Real.log / ENNReal.log and exponential EReal.exp; reason: every statement is invariant under a change of base (each side scales by the same factor, or the base cancels inside exp(log ·)); p. 6 fixes no base
--   - encoding: divergences and entropies with values in the extended reals → EReal (divergences, entropies, ℓ_ε) and ℝ≥0∞ (Q-quantities, Bures seminorm, error bounds); reason: Lean convention for ±∞; the paper's values ±∞ are represented exactly, and no ⊥ + ⊤ sum arises because the measured divergences of a state are never −∞
--   - encoding: supremum of the real objective of the first program → supremum in ℝ≥0∞ of the objective truncated at 0; reason: the feasible point B = C = 0, t = 0 has value 0, so truncating negative values at 0 does not change the supremum
-- source:
--   Regula and Tomamichel, Rethinking quantum smooth entropies: Tight one-shot analysis of quantum privacy amplification, arXiv:2603.04493v5, Corollary 7, p. 18

import Mathlib
import Definitions.hex_fc.hex_5a.Def_MeasSmoothPA_Basic
import Definitions.hex_d1.hex_27.Def_MeasSmoothPA_Divergences
import Definitions.hex_eb.hex_1e.Def_MeasSmoothPA_Bures

open Matrix
open scoped Kronecker ComplexOrder ENNReal

namespace MeasSmoothPA

/-- **Corollary 7** (Regula–Tomamichel, arXiv:2603.04493v5, Corollary 7, pp. 18-19). For any quantum
state `ρ`, any `σ ≥ 0` and any `ε ∈ [0, 1)`, `D_2^{ε,𝕄}(ρ‖σ)` is the logarithm of the optimal value
of each of the two semidefinite programs of (62):

* `log sup_{B,C,t}{2 Tr Bρ - 2εt - Tr Cσ | B, C ≥ 0, B ≤ t𝟙, [[C, B], [B, 𝟙]] ≥ 0}`;
* `log inf_{Z,T,R}{Tr T | T ≥ 0, Z ∈ ℂ^{d×d}, Re(Z) = R, R ≤ ρ, Tr(ρ - R) ≤ ε, [[σ, Z], [Z†, T]] ≥ 0}`,
  with `Re(Z) = ½(Z + Z†)`. -/
theorem corollary_7 {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ)
    (hρ : IsState ρ) (hσ : σ.PosSemidef) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    D2εM ε ρ σ = ENNReal.log (sdpSup ρ σ ε) ∧ D2εM ε ρ σ = ENNReal.log (sdpInf ρ σ ε) := by sorry

end MeasSmoothPA
