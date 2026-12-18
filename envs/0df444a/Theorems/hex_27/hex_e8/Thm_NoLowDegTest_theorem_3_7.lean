-- Prove2me | Theorems.hex_27.hex_e8.Thm_NoLowDegTest_theorem_3_7
-- name    : NoLowDegTest.theorem_3_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:47:51.25594+00:00
-- url     : https://prove2.me/theorems/27e8380d-e1f9-5e84-ab14-a09280da2a1a
-- title:
--   Theorem 3.7 — $D_{\mathrm{tr}}(\rho^t_{\mathrm{all}},\rho^t_{\mathrm{Haar}})\le t(t-1)/n$
-- statement:
--   Let $q$ be prime, $n\ge1$ and $t\in\mathbb N$. Then $D_{\mathrm{tr}}(\rho^t_{\mathrm{all}},\rho^t_{\mathrm{Haar}})\le t(t-1)/n$, where $\rho^t_{\mathrm{all}}$ is the $t$-copy average of uniformly random $\mathbb F_q$-phase states on $\mathbb C^n$ and $\rho^t_{\mathrm{Haar}}=\mathbb E_{|\vartheta\rangle\sim\mathrm{Haar}}|\vartheta\rangle\langle\vartheta|^{\otimes t}$.
--
--   Differences from the source:
--   - encoding: [n], Haar measure on the unit sphere of ℂ^n → a nonempty finite index type ι; the law of U|i₀⟩ for U Haar on the unitary group; reason: the unitarily invariant probability measure on unit vectors; n = |ι| ≥ 1
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Theorem 3.7, p. 13

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_66.hex_1e.Def_NoLowDegTest_Haar

set_option autoImplicit false

open Matrix ComplexOrder MeasureTheory

namespace NoLowDegTest

/-- Theorem 3.7, arXiv:2608.00265v1, p. 13 (proof in Appendix B, pp. 35-37):
`D_tr(ρ^t_all, ρ^t_Haar) ≤ t(t−1)/n`, `n = |ι| ≥ 1`. -/
theorem theorem_3_7 {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : ℕ} [Fact q.Prime]
    (t : ℕ) :
    traceNorm (rho (⊤ : Submodule (ZMod q) (ι → ZMod q)) t - rhoHaar ι t) / 2 ≤
      (t : ℝ) * ((t : ℝ) - 1) / (Fintype.card ι : ℝ) := by sorry

end NoLowDegTest
