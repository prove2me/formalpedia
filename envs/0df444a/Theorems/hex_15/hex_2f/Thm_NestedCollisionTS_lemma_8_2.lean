-- Prove2me | Theorems.hex_15.hex_2f.Thm_NestedCollisionTS_lemma_8_2
-- name    : NestedCollisionTS.lemma_8_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:14:10.4509+00:00
-- url     : https://prove2.me/theorems/152faf69-d949-5b07-b970-2ff5adec74a1
-- title:
--   Lemma 8.2 — alternating projectors: P^{(1)}_{FlipTest} ≤ (P^{(k)}_{FlipTest})^{1/(2k−1)}
-- statement:
--   **Lemma 8.2** (arXiv:2602.23763v3, p. 39; [Liu22, Lemma 6.5]). Let $P^{(k)}_{\mathsf{FlipTest}}=\|(\Pi^{\mathcal A',\{y_H\}}_{\mathsf{FlipTest}}\Pi_{\mathsf{reset}})^k(|\psi_{st}\rangle|0\rangle_A|0\rangle_S|0\rangle_B)\|^2$, where $\Pi_{\mathsf{reset}}=|0\rangle\langle0|_S\otimes|0\rangle\langle0|_B$. Then $P^{(1)}_{\mathsf{FlipTest}}\le\big(P^{(k)}_{\mathsf{FlipTest}}\big)^{1/(2k-1)}$ for every $k\ge1$, every algorithm $\mathcal A'$, every $\{y_H\}$ and every $S$-qubit advice.
--
--   Differences from the source:
--   - encoding: 𝒜' a unitary on XUWARD with PhO queries and Output operations (p. 38) → a list of unitaries on Q × A, PhO queries and Output operations, each reading x, u through a port into Q × A; Gen the Householder reflection mapping |0⟩ to the uniform superposition; reason: format of the registers; every quantity uses Gen only on |0⟩_S and through Gen† followed by Π_reset or a norm
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Lemma 8.2, p. 39

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_70.hex_c3.Def_NestedCollisionTS_Models
import Definitions.hex_cf.hex_84.Def_NestedCollisionTS_Compressed
import Definitions.hex_a9.hex_9a.Def_NestedCollisionTS_Advice

set_option autoImplicit false

open NestedCollisionTS

namespace NestedCollisionTS

/-- **Lemma 8.2** (arXiv:2602.23763v3, p. 39; [Liu22, Lemma 6.5], proved in Appendix A). Let
`P^{(k)}_{FlipTest} := ‖(Π^{𝒜',{y_H}}_{FlipTest} Π_reset)^k (|ψ_st⟩|0⟩_A|0⟩_S|0⟩_B)‖²` where
`Π_reset := |0⟩_S⟨0| ⊗ |0⟩_B⟨0|`. Then `P^{(1)}_{FlipTest} ≤ (P^{(k)}_{FlipTest})^{1/(2k-1)}`
(for every round number `k ≥ 1`, every algorithm `𝒜'`, every target sequence `{y_H}` and every
`S`-qubit advice `|ψ_{H,r̂}⟩`). -/
theorem lemma_8_2 {Q : Type} [Fintype Q] [DecidableEq Q] {M l n : ℕ} [NeZero M] (A' : AdvAlg Q M l n)
    (yH : DStd M n → Fin (2 ^ n)) (adv : DStd M n → OutReg M l 1 → Q → ℂ) (hadv : IsAdvice adv)
    (k : ℕ) (hk : 1 ≤ k) :
    pFlip A' yH adv 1 ≤ (pFlip A' yH adv k) ^ ((1 : ℝ) / (2 * (k : ℝ) - 1)) := by sorry

end NestedCollisionTS
