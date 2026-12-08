-- Prove2me | Theorems.hex_15.hex_de.Thm_InfoPotentialQIC_lemma_4_3
-- name    : InfoPotentialQIC.lemma_4_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:04.361961+00:00
-- url     : https://prove2.me/theorems/15de541a-c51a-5145-a39a-525c960b0735
-- title:
--   Lemma 4.3 — correctness forces a potential gain of order $\gamma_\varepsilon\sqrt p$
-- statement:
--   There are universal constants $c_0,C_3,C_4,C_5>0$ and $p_0\in(0,1/2]$ such that for every valid safe purified protocol $\Pi$ for AND with at most $r$ messages in which Bob outputs the answer with worst-case error at most $\varepsilon\le1/3$, with $\gamma_\varepsilon=1-2\sqrt{\varepsilon(1-\varepsilon)}$, $I_0=\mathrm{QIC}(\Pi,\mu_0)$ and the reference $\alpha=\operatorname{diag}(2/3,1/3)$: if $I_0\le c_0\gamma_\varepsilon^2$, then for every $p\in[0,p_0]$,
--   $$V(\rho_r(p))-V(\rho_0(p))\ge C_3\gamma_\varepsilon\sqrt p-C_4I_0-C_5p,$$
--   where $\rho_r(p)$ is the state after the last message and $\rho_0(p)$ the initial state under $\mu_p$.
--
--   Differences from the source:
--   - encoding: safe protocol: input registers kept unchanged and used only as controls (Definition 2.7) → `SafeProtocol`: input-controlled isometries U_x (Alice), U_y (Bob) on the workspaces and a y-controlled final POVM; its QIC and its worst-case error are those of the pure protocol `toPure` (input registers adjoined, Σ_x |x⟩⟨x| ⊗ U_x); reason: a safe protocol is exactly a pure protocol whose isometries have this block form; same instances
--   - reading: log (base unspecified) in S, I, QIC (Definition 2.1) → log₂ (bits); reason: Lemma 6.1 (1 − F ≤ I(X:B)) is false in nats (orthogonal pure states give 1 > ln 2); all statements are consistent in bits, the paper's convention for qubit counts
--   - reading: a protocol 'with r rounds' → at most r messages (`numMessages ≤ r`); reason: the paper counts rounds as individual messages (Section 1.1) and pads to exactly r messages with trivial messages (proof of Theorem 1.1), so 'at most r' is the same class
-- source:
--   Yao and Zhou, Information Potential: A Variational Approach to Quantum Information Complexity, arXiv:2609.39328v2, Lemma 4.3, p. 17

import Mathlib
import Definitions.hex_57.hex_1e.Def_InfoPotentialQIC_AND

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC

/-- Yao and Zhou, arXiv:2609.39328v2, Lemma 4.3, p. 17. There are universal constants
`c₀, C₃, C₄, C₅ > 0` and `p₀ ∈ (0, 1/2]` such that for every safe purified protocol `Π` with `r`
rounds for AND in which Bob outputs the answer with worst-case error at most `ε ≤ 1/3`, with
`γ_ε = 1 − 2√(ε(1 − ε))` and `I₀ = QIC(Π, μ₀)`: if `I₀ ≤ c₀ γ_ε²`, then for every `p ∈ [0, p₀]`,
`V(ρ_r(p)) − V(ρ_0(p)) ≥ C₃ γ_ε √p − C₄ I₀ − C₅ p`. -/
theorem lemma_4_3 :
    ∃ c0 C3 C4 C5 p0 : ℝ, 0 < c0 ∧ 0 < C3 ∧ 0 < C4 ∧ 0 < C5 ∧ 0 < p0 ∧ p0 ≤ 1 / 2 ∧
      ∀ (r : ℕ) (ε : ℝ), ε ≤ 1 / 3 → ∀ P : SafeProtocol Bool Bool Bool, P.IsValid →
        P.numMessages ≤ r → P.ComputesWithin AND ε →
          P.QIC mu0 ≤ c0 * gammaErr ε ^ 2 →
          ∀ p ∈ Set.Icc (0 : ℝ) p0,
            C3 * gammaErr ε * Real.sqrt p - C4 * P.QIC mu0 - C5 * p ≤
              P.potentialAt alphaAND (muP p) P.numMessages - P.potentialAt alphaAND (muP p) 0 := by sorry

end InfoPotentialQIC
