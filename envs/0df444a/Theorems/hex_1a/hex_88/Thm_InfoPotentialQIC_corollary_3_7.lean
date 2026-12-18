-- Prove2me | Theorems.hex_1a.hex_88.Thm_InfoPotentialQIC_corollary_3_7
-- name    : InfoPotentialQIC.corollary_3_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:37.193485+00:00
-- url     : https://prove2.me/theorems/1a88d643-19d9-5753-9e27-12579f7cc442
-- title:
--   Corollary 3.7 — summed Alice-to-Bob potential increments are at most $C_1\cdot\mathrm{QIC}$
-- statement:
--   There is a universal constant $C_1>0$ such that for every valid safe purified protocol $\Pi$, every input distribution $\mu$ and every positive definite reference $\alpha$ on $T=R_X$, with $I_A$ the set of Alice-to-Bob messages and $\rho_i$ the protocol states of Definition 3.6,
--   $$0\le\sum_{i\in I_A}\big(V(\rho_i)-V(\rho_{i-1})\big)\le C_1\,\mathrm{QIC}(\Pi,\mu).$$
--
--   Differences from the source:
--   - encoding: safe protocol: input registers kept unchanged and used only as controls (Definition 2.7) → `SafeProtocol`: input-controlled isometries U_x (Alice), U_y (Bob) on the workspaces and a y-controlled final POVM; its QIC and its worst-case error are those of the pure protocol `toPure` (input registers adjoined, Σ_x |x⟩⟨x| ⊗ U_x); reason: a safe protocol is exactly a pure protocol whose isometries have this block form; same instances
--   - reading: log (base unspecified) in S, I, QIC (Definition 2.1) → log₂ (bits); reason: Lemma 6.1 (1 − F ≤ I(X:B)) is false in nats (orthogonal pure states give 1 > ln 2); all statements are consistent in bits, the paper's convention for qubit counts
--   - reading: the fixed reference α_T of the potential (unspecified in Corollary 3.7) → every positive definite density α on R_X, chosen after C₁; reason: Definition 3.1 allows any fixed positive definite reference and the proof (via Theorem 3.5) uses none of its properties; C₁ is universal
-- source:
--   Yao and Zhou, Information Potential: A Variational Approach to Quantum Information Complexity, arXiv:2609.39328v2, Corollary 3.7, p. 13

import Mathlib
import Definitions.hex_8a.hex_dd.Def_InfoPotentialQIC_Protocol

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC

/-- Yao and Zhou, arXiv:2609.39328v2, Corollary 3.7, p. 13. There is a universal `C₁ > 0` such
that for every safe purified protocol `Π`, every input distribution `μ` and every positive definite
reference `α` on `T = R_X`, with `I_A` the Alice-to-Bob messages,
`0 ≤ Σ_{i ∈ I_A} (V(ρ_i) − V(ρ_{i−1})) ≤ C₁ QIC(Π, μ)`. -/
theorem corollary_3_7 :
    ∃ C1 : ℝ, 0 < C1 ∧
      ∀ (X Y O : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype O]
        (P : SafeProtocol X Y O), P.IsValid →
        ∀ μ : X × Y → ℝ, IsDist μ → ∀ α : Matrix X X ℂ, IsPosDefDensity α →
          0 ≤ P.aliceIncrementSum α μ ∧ P.aliceIncrementSum α μ ≤ C1 * P.QIC μ := by sorry

end InfoPotentialQIC
