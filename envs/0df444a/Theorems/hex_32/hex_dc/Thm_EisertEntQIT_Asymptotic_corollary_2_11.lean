-- Prove2me | Theorems.hex_32.hex_dc.Thm_EisertEntQIT_Asymptotic_corollary_2_11
-- name    : EisertEntQIT.Asymptotic.corollary_2_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:25:09.251121+00:00
-- url     : https://prove2.me/theorems/32dc4f5a-f0d3-5356-a2fb-082d3a6d3bb0
-- title:
--   Corollary 2.11 — $E_M$ is truly subadditive: $E_M(\sigma\otimes\rho)\le E_M(\sigma)+E_M(\rho)$ always, strictly for $\sigma=\rho=\sigma_a$ on $\mathbb C^3\otimes\mathbb C^3$
-- statement:
--   $E_M$ is truly subadditive:
--
--   1. (subadditivity, p. 31) for all finite-dimensional systems and all states $\sigma\in\mathcal S(\mathcal H_A^{(1)}\otimes\mathcal H_B^{(1)})$, $\rho\in\mathcal S(\mathcal H_A^{(2)}\otimes\mathcal H_B^{(2)})$, with $\sigma\otimes\rho$ on $(\mathcal H_A^{(1)}\otimes\mathcal H_A^{(2)})\otimes(\mathcal H_B^{(1)}\otimes\mathcal H_B^{(2)})$ (Fig. 2.1),
--   $$E_M(\sigma\otimes\rho)\le E_M(\sigma)+E_M(\rho);$$
--   2. (strictness, with the witness of p. 35) for the antisymmetric Werner state $\sigma_a=\pi_a/\operatorname{tr}[\pi_a]$ on $\mathbb C^3\otimes\mathbb C^3$,
--   $$E_M(\sigma_a\otimes\sigma_a)<E_M(\sigma_a)+E_M(\sigma_a).$$
--
--   Here $E_M(\sigma)=\min_{\rho\in\mathcal D_\sigma(\mathcal H)}S(\sigma\|\rho)$ (2.28).
--
--   Differences from the source:
--   - reading: “E_M is truly subadditive” → (∀ finite systems, ∀ states σ, ρ: E_M(σ⊗ρ) ≤ E_M(σ) + E_M(ρ)) ∧ E_M(σ_a⊗σ_a) < E_M(σ_a) + E_M(σ_a) on ℂ³⊗ℂ³; reason: p. 31 defines subadditivity as the inequality for all such states; “truly” means the inequality is strict for some state, and the text before the corollary (p. 35) derives it for σ_a⊗σ_a from the Werner–Vollbrecht example (E_M(σ_a) = 1, E_M(σ_a⊗σ_a) ≤ log₂ 3) — the witness is the book's
--   - encoding: S(σ‖ρ) = tr[σ(log₂σ − log₂ρ)], +∞ when supp σ ⊄ supp ρ → the published WildeQIT.QMemory.qRelEntropy σ ρ (base 2, EReal, ⊤ unless ker ρ ⊆ ker σ); reason: same functional on states; base 2 as on p. 12
--   - encoding: min over D_σ(H) → infimum (⨅) in EReal; reason: the book's minima are attained (compact feasible sets, lower semicontinuous S), so minimum and infimum coincide; the feasible sets are nonempty on states (they contain tr_B σ ⊗ tr_A σ, resp. the maximally mixed state), so the empty-set value +∞ does not occur
--   - encoding: H^{(1)}, H^{(2)} bipartite systems; ℂ³⊗ℂ³ → arbitrary finite index types a₁ × b₁, a₂ × b₂ (Alice first), tensorAcross regrouping Alice's factors together; Fin 3 × Fin 3 for the witness; reason: Lean convention for finite-dimensional systems; the regrouping is Fig. 2.1's
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Corollary 2.11, p. 35

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_8f.hex_3c.Def_WildeQIT_QMemory_qRelEntropy
import Definitions.hex_e2.hex_47.Def_EisertEntQIT_Asymptotic_Basic
import Definitions.hex_83.hex_65.Def_EisertEntQIT_Asymptotic_Measures
import Definitions.hex_e8.hex_49.Def_EisertEntQIT_Asymptotic_Werner

namespace EisertEntQIT.Asymptotic

open WildeQIT

/-- **Corollary 2.11** (Eisert, *Entanglement in Quantum Information Theory*,
arXiv:quant-ph/0610253v1, Corollary 2.11, p. 35, PDF 45): "`E_M` is truly subadditive."

(1) Subadditivity (p. 31): `E_M(σ ⊗ ρ) ≤ E_M(σ) + E_M(ρ)` for all states `σ` on
`H_A^{(1)} ⊗ H_B^{(1)}` and `ρ` on `H_A^{(2)} ⊗ H_B^{(2)}`, with `σ ⊗ ρ` on
`(H_A^{(1)} ⊗ H_A^{(2)}) ⊗ (H_B^{(1)} ⊗ H_B^{(2)})` (Fig. 2.1).

(2) Strictness, with the witness of the text (p. 35): for the antisymmetric Werner state `σ_a` on
`ℂ³ ⊗ ℂ³`, `E_M(σ_a ⊗ σ_a) < E_M(σ_a) + E_M(σ_a)`. -/
theorem corollary_2_11 :
    (∀ (a₁ b₁ a₂ b₂ : Type) [Fintype a₁] [DecidableEq a₁] [Fintype b₁] [DecidableEq b₁]
        [Fintype a₂] [DecidableEq a₂] [Fintype b₂] [DecidableEq b₂]
        (σ : Matrix (a₁ × b₁) (a₁ × b₁) ℂ) (ρ : Matrix (a₂ × b₂) (a₂ × b₂) ℂ),
        IsDensityOperator σ → IsDensityOperator ρ →
          EisertEntQIT.ModifiedREE.modRelEnt (EisertEntQIT.ModifiedREE.tensorAcross σ ρ) ≤ EisertEntQIT.ModifiedREE.modRelEnt σ + EisertEntQIT.ModifiedREE.modRelEnt ρ) ∧
    EisertEntQIT.ModifiedREE.modRelEnt (EisertEntQIT.ModifiedREE.tensorAcross (sigmaAnti 3) (sigmaAnti 3)) <
      EisertEntQIT.ModifiedREE.modRelEnt (sigmaAnti 3) + EisertEntQIT.ModifiedREE.modRelEnt (sigmaAnti 3) := by sorry

end EisertEntQIT.Asymptotic
