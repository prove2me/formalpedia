-- Prove2me | Theorems.hex_26.hex_6f.Thm_NestedCollisionTS_lemma_B_1
-- name    : NestedCollisionTS.lemma_B_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:03:38.749804+00:00
-- url     : https://prove2.me/theorems/266f8a11-6006-5cc0-a0ef-dc9e8f832bba
-- title:
--   Lemma B.1 — the Walsh coefficients of E_θ(x) = e^{iθ|x|} are A_θ^{n−j} B_θ^j
-- statement:
--   **Lemma B.1** (arXiv:2602.23763v3, p. 70). For $\theta\in\mathbb R$ let $E_\theta(x)=e^{i\theta|x|}$ on $\{0,1\}^n$. If $S\subseteq[n]$ and $|S|=j$, then $\widehat{E_\theta}(S)=A_\theta^{n-j}B_\theta^{j}$, where $A_\theta=(1+e^{i\theta})/2$ and $B_\theta=(1-e^{i\theta})/2$.
--
--   Differences from the source: none.
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Lemma B.1, p. 70

import Mathlib
import Definitions.hex_3c.hex_46.Def_NestedCollisionTS_Fourier

set_option autoImplicit false

open NestedCollisionTS

namespace NestedCollisionTS

/-- **Lemma B.1** (arXiv:2602.23763v3, p. 70). For `θ ∈ ℝ` define `E_θ(x) = e^{iθ|x|}` on `{0,1}^n`.
If `S ⊆ [n]` and `|S| = j`, then `Ê_θ(S) = A_θ^{n-j} B_θ^j` with `A_θ = (1 + e^{iθ})/2`,
`B_θ = (1 − e^{iθ})/2`. -/
theorem lemma_B_1 (n : ℕ) (θ : ℝ) (S : Finset (Fin n)) :
    walshCoeffC (expHw θ) S =
      ((1 + Complex.exp (Complex.I * θ)) / 2) ^ (n - S.card) *
        ((1 - Complex.exp (Complex.I * θ)) / 2) ^ S.card := by sorry

end NestedCollisionTS
