-- Prove2me | Theorems.hex_0e.hex_f6.Thm_YardMAC_Supplementary_eq_6_3_6_4
-- name    : YardMAC.Supplementary.eq_6_3_6_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:25:52.224424+00:00
-- url     : https://prove2.me/theorems/0ef65642-8868-577c-9180-8f7bb6b9ce86
-- title:
--   Eq. (6.3)–(6.4) — $F>1-\epsilon\Rightarrow T\le2\sqrt\epsilon$ and $T\le\epsilon\Rightarrow F>1-\epsilon$ (corrected: (6.4) for $0<\epsilon\le1$)
-- statement:
--   Let $\rho,\sigma$ be density matrices on the same finite-dimensional complex Hilbert space, $F=F(\rho,\sigma)=(\operatorname{Tr}\sqrt{\sqrt\rho\,\sigma\sqrt\rho})^2$ the squared fidelity and $T=|\rho-\sigma|_1$ the unhalved trace distance. Then
--
--   (6.3) for every $0\le\epsilon\le1$: $\;F>1-\epsilon\;\Rightarrow\;T\le2\sqrt\epsilon$;
--
--   (6.4) for every $0<\epsilon\le1$: $\;T\le\epsilon\;\Rightarrow\;F>1-\epsilon$.
--
--   Both implications are stated in one item, as the two conjuncts of the conclusion.
--
--   Differences from the source:
--   - correction: (6.4) "valid for 0 ≤ ε ≤ 1" → (6.4) for 0 < ε ≤ 1 ((6.3) keeps 0 ≤ ε ≤ 1); reason: at ε = 0 (6.4) is false: for ρ = σ, T = 0 ≤ 0 but F = 1 is not > 1 − 0; for 0 < ε ≤ 1 it follows from (6.2) (F ≥ (1 − T/2)² > 1 − T ≥ 1 − ε when T > 0, and F = 1 > 1 − ε when T = 0), so the strict conclusion is kept and only the case ε = 0 is excluded
--   - encoding: density matrices on "the same (or isomorphic) Hilbert spaces" → two density matrices indexed by one finite type A; reason: an isomorphism is a relabelling of a basis, which changes neither F nor T
-- source:
--   arXiv:quant-ph/0506050v1, Eq. (6.3)–(6.4), p. 73

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_53.hex_4a.Def_QAlgorithms_Papers_Independent_Information100_P67

noncomputable section

namespace YardMAC.Supplementary

open QAlgorithms
open QAlgorithms.Papers.Independent.Information100.P67 (squaredFidelity)

/-- Eq. (6.3)–(6.4), p. 73 (PDF 82), `F` the squared fidelity and `T = |ρ − σ|₁` (unhalved).
(6.3): for `0 ≤ ε ≤ 1`, `F > 1 − ε ⇒ T ≤ 2√ε`.
(6.4), corrected: for `0 < ε ≤ 1`, `T ≤ ε ⇒ F > 1 − ε`. The printed range `0 ≤ ε ≤ 1` fails for
(6.4) at `ε = 0` (`ρ = σ`: `T = 0 ≤ 0` but `F = 1` is not `> 1`). -/
theorem eq_6_3_6_4 {A : Type*} [Fintype A] [DecidableEq A]
    (ρ σ : Matrix A A ℂ) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    (∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      1 - ε < squaredFidelity ρ σ → traceNorm (ρ - σ) ≤ 2 * Real.sqrt ε) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      traceNorm (ρ - σ) ≤ ε → 1 - ε < squaredFidelity ρ σ) := by sorry

end YardMAC.Supplementary
