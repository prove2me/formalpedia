-- Prove2me | Theorems.hex_28.hex_1b.Thm_InfoPotentialQIC_lemma_4_1
-- name    : InfoPotentialQIC.lemma_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:00.495098+00:00
-- url     : https://prove2.me/theorems/281b34f3-5253-5806-a7b9-1f8e0b3e751c
-- title:
--   Lemma 4.1 — Alice-to-Bob potential increments under $\mu_0$ are at most $C_1 I_0$
-- statement:
--   There is a universal constant $C_1>0$ such that for every valid safe purified protocol $\Pi$ for AND with at most $r$ messages in which Bob outputs the answer with worst-case error at most $\varepsilon\le1/3$, with $I_0=\mathrm{QIC}(\Pi,\mu_0)$, $\rho_i(0)$ the protocol state after the $i$-th message under $\mu_0$, $\rho_0(0)$ the initial state, $I_A$ the Alice-to-Bob messages and the reference $\alpha=\operatorname{diag}(2/3,1/3)$,
--   $$0\le\sum_{i\in I_A}\big(V(\rho_i(0))-V(\rho_{i-1}(0))\big)\le C_1I_0.$$
--
--   Differences from the source:
--   - encoding: safe protocol: input registers kept unchanged and used only as controls (Definition 2.7) → `SafeProtocol`: input-controlled isometries U_x (Alice), U_y (Bob) on the workspaces and a y-controlled final POVM; its QIC and its worst-case error are those of the pure protocol `toPure` (input registers adjoined, Σ_x |x⟩⟨x| ⊗ U_x); reason: a safe protocol is exactly a pure protocol whose isometries have this block form; same instances
--   - reading: log (base unspecified) in S, I, QIC (Definition 2.1) → log₂ (bits); reason: Lemma 6.1 (1 − F ≤ I(X:B)) is false in nats (orthogonal pure states give 1 > ln 2); all statements are consistent in bits, the paper's convention for qubit counts
--   - reading: a protocol 'with r rounds' → at most r messages (`numMessages ≤ r`); reason: the paper counts rounds as individual messages (Section 1.1) and pads to exactly r messages with trivial messages (proof of Theorem 1.1), so 'at most r' is the same class
-- source:
--   Yao and Zhou, Information Potential: A Variational Approach to Quantum Information Complexity, arXiv:2609.39328v2, Lemma 4.1, p. 16

import Mathlib
import Definitions.hex_57.hex_1e.Def_InfoPotentialQIC_AND

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC

/-- Yao and Zhou, arXiv:2609.39328v2, Lemma 4.1, p. 16. There is a universal `C₁ > 0` such that
for every safe purified protocol `Π` with `r` rounds for AND in which Bob outputs the answer with
worst-case error at most `ε ≤ 1/3`, with `I₀ = QIC(Π, μ₀)` and `I_A` the Alice-to-Bob messages,
`0 ≤ Σ_{i ∈ I_A} (V(ρ_i(0)) − V(ρ_{i−1}(0))) ≤ C₁ I₀` (reference `α = diag(2/3, 1/3)`). -/
theorem lemma_4_1 :
    ∃ C1 : ℝ, 0 < C1 ∧
      ∀ (r : ℕ) (ε : ℝ), ε ≤ 1 / 3 → ∀ P : SafeProtocol Bool Bool Bool, P.IsValid →
        P.numMessages ≤ r → P.ComputesWithin AND ε →
          0 ≤ P.aliceIncrementSum alphaAND mu0 ∧
            P.aliceIncrementSum alphaAND mu0 ≤ C1 * P.QIC mu0 := by sorry

end InfoPotentialQIC
