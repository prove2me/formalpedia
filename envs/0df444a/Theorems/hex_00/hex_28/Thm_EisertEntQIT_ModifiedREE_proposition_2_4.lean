-- Prove2me | Theorems.hex_00.hex_28.Thm_EisertEntQIT_ModifiedREE_proposition_2_4
-- name    : EisertEntQIT.ModifiedREE.proposition_2_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:09:08.596197+00:00
-- url     : https://prove2.me/theorems/002806b9-af02-5cf9-9e6e-902eca3f272a
-- title:
--   Proposition 2.4 — the modified relative entropies of entanglement $E_M$ and $B_M$ are entanglement monotones
-- statement:
--   Let $\mathcal H=\mathbb C^N\otimes\mathbb C^N$. For a state $\sigma$ let $\mathcal D_\sigma(\mathcal H)$ (resp. $\mathcal P_\sigma(\mathcal H)$) be the separable (resp. PPT) states $\rho$ that are locally identical to $\sigma$, $\operatorname{tr}_A[\rho]=\operatorname{tr}_A[\sigma]$ and $\operatorname{tr}_B[\rho]=\operatorname{tr}_B[\sigma]$, and let
--   $$E_M(\sigma)=\min_{\rho\in\mathcal D_\sigma(\mathcal H)}S(\sigma\|\rho),\qquad B_M(\sigma)=\min_{\rho\in\mathcal P_\sigma(\mathcal H)}S(\sigma\|\rho)\qquad(2.28)\text{–}(2.29)$$
--   with $S(\sigma\|\rho)=\operatorname{tr}[\sigma(\log_2\sigma-\log_2\rho)]$. Then $E_M$ and $B_M$ are entanglement monotones:
--
--   (i) they are nonnegative on states, finite (real-valued) on every state, and vanish on separable states;
--   (ii) they are convex, $E(\sum_ip_i\sigma_i)\le\sum_ip_iE(\sigma_i)$;
--   (iii) under a local generalized measurement of either party, with outcome states $\sigma_i$ occurring with probabilities $p_i$, $E(\sigma)\ge\sum_ip_iE(\sigma_i)$.
--
--   Differences from the source:
--   - encoding: S(σ‖ρ) = tr[σ(log₂σ − log₂ρ)], +∞ when supp σ ⊄ supp ρ → the published WildeQIT.QMemory.qRelEntropy σ ρ (base 2, EReal, ⊤ unless ker ρ ⊆ ker σ); reason: same functional on states; the +∞ convention is the one the book uses for E_1 (p. 33)
--   - encoding: min over D_σ(H) and P_σ(H) → infimum (⨅) in EReal; reason: the book's minima are attained (compact sets, lower semicontinuous S), so the minimum and the infimum coincide; the infimum of an empty set is +∞ and does not occur for states
--   - encoding: H = ℂ^N ⊗ ℂ^N, states S(H) → matrices indexed by Fin N × Fin N (Alice first), states = WildeQIT.IsDensityOperator (PSD, trace one); reason: Lean convention for finite-dimensional systems; same instances
--   - encoding: condition (i): E : S(H) → ℝ → EReal-valued E_M, B_M with IsEntanglementMonotone plus an explicit clause E_M(σ) ≠ ⊤ and B_M(σ) ≠ ⊤ for every state σ; reason: same content: real values on states are the finiteness clause
--   - reading: (iii) monotonicity when "one of the parties, say, Alice" performs a local generalized measurement → IsEntanglementMonotone requires (2.3) for local measurements of Alice (A ⊗ 1) and of Bob (1 ⊗ B); reason: condition (iii) concerns either party; the proofs end with "The same argument applies to the other party" (p. 28)
--   - encoding: local generalized measurement (2.2): outcomes i = 1..K, Kraus operators A_{i,j}, σ_i = ∑_j(A_{i,j}⊗1)σ(A_{i,j}⊗1)†/p_i → outcome set ι and inner index κ arbitrary finite types; postState is the zero matrix when p_i = 0 and enters with weight p_i = 0 (EReal: 0·(+∞) = 0); reason: a common inner index set is obtained by padding with zero operators; the p_i = 0 convention only fixes an undefined term of weight zero
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Proposition 2.4, p. 27

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_8f.hex_3c.Def_WildeQIT_QMemory_qRelEntropy
import Definitions.hex_5f.hex_dd.Def_EisertEntQIT_ModifiedREE_Basic
import Definitions.hex_51.hex_f4.Def_EisertEntQIT_ModifiedREE_Measures

namespace EisertEntQIT.ModifiedREE

open WildeQIT

/-- **Proposition 2.4** (Eisert, *Entanglement in Quantum Information Theory*,
arXiv:quant-ph/0610253v1, Proposition 2.4, p. 27, PDF 37): "`E_M` and `B_M` are entanglement
monotones."

On `H = ℂ^N ⊗ ℂ^N`, the modified relative entropy of entanglement
`E_M(σ) = min_{ρ ∈ D_σ(H)} S(σ‖ρ)` (2.28) and its PPT analogue `B_M(σ) = min_{ρ ∈ P_σ(H)} S(σ‖ρ)`
(2.29), where `D_σ(H)` (`P_σ(H)`) are the separable (PPT) states with the same two marginals as
`σ`, both satisfy conditions (i)–(iii) of an entanglement monotone (for local measurements of
either party), and both are real-valued (finite) on every state, as condition (i)'s
`E : S(H) → ℝ` requires. -/
theorem proposition_2_4 {N : ℕ} :
    IsEntanglementMonotone (modRelEnt (a := Fin N) (b := Fin N)) ∧
      IsEntanglementMonotone (modRelEntPPT (a := Fin N) (b := Fin N)) ∧
        ∀ σ : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ, IsDensityOperator σ →
          modRelEnt σ ≠ ⊤ ∧ modRelEntPPT σ ≠ ⊤ := by sorry

end EisertEntQIT.ModifiedREE
