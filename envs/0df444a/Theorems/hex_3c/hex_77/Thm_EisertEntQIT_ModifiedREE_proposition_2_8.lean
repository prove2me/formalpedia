-- Prove2me | Theorems.hex_3c.hex_77.Thm_EisertEntQIT_ModifiedREE_proposition_2_8
-- name    : EisertEntQIT.ModifiedREE.proposition_2_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:09:05.757428+00:00
-- url     : https://prove2.me/theorems/3c7742cf-3844-5856-bb95-2308bb23d1a2
-- title:
--   Proposition 2.8 — $E_1$ is fully additive: $E_1(\sigma\otimes\rho)=E_1(\sigma)+E_1(\rho)$
-- statement:
--   Let $\sigma$ be a state on $\mathcal H_A^{(1)}\otimes\mathcal H_B^{(1)}$ and $\rho$ a state on $\mathcal H_A^{(2)}\otimes\mathcal H_B^{(2)}$ (finite-dimensional), and regard $\sigma\otimes\rho$ as a state on $(\mathcal H_A^{(1)}\otimes\mathcal H_A^{(2)})\otimes(\mathcal H_B^{(1)}\otimes\mathcal H_B^{(2)})$: Alice holds both $A$ systems and Bob both $B$ systems (Fig. 2.1). Then
--   $$E_1(\sigma\otimes\rho)=E_1(\sigma)+E_1(\rho),$$
--   where $E_1(\tau)=\min_{\omega\in\mathcal D_\tau}\min_{\rho'\in\mathcal D_\tau}S(\rho'\|1\cdot\tau+0\cdot\omega)=\min_{\rho'\in\mathcal D_\tau}S(\rho'\|\tau)$ is (2.42) at $\mu=1$ on the respective bipartite space, and the sum is taken in $[0,+\infty]$. This is full additivity (2.48).
--
--   Differences from the source:
--   - encoding: S(σ‖ρ) = tr[σ(log₂σ − log₂ρ)], +∞ when supp σ ⊄ supp ρ → the published WildeQIT.QMemory.qRelEntropy σ ρ (base 2, EReal, ⊤ unless ker ρ ⊆ ker σ); reason: same functional on states; the +∞ convention is the one the book uses for E_1 (p. 33)
--   - encoding: min over ω, ρ ∈ D_σ(H) → infimum (⨅) in EReal; reason: the book's minima are attained (compact sets, lower semicontinuous S), so the minimum and the infimum coincide; the infimum of an empty set is +∞ and does not occur for states
--   - reading: E_1 defined by (2.42) on H = ℂ^N ⊗ ℂ^N; full additivity (2.48) for σ ∈ S(H_A^(1) ⊗ H_B^(1)), ρ ∈ S(H_A^(2) ⊗ H_B^(2)) → muRelEnt 1 on arbitrary finite bipartite index types a₁ × b₁, a₂ × b₂ and (a₁ × a₂) × (b₁ × b₂); reason: (2.48) evaluates E on H^(1), H^(2) and H^(1) ⊗ H^(2), whose local dimensions differ and are not fixed by the book; (2.42) is applied verbatim on each
--   - encoding: σ ⊗ ρ with the local structure of Fig. 2.1 → tensorAcross σ ρ, indexed by (a₁ × a₂) × (b₁ × b₂); reason: the regrouping of tensor factors made explicit
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Proposition 2.8, p. 32

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_8f.hex_3c.Def_WildeQIT_QMemory_qRelEntropy
import Definitions.hex_5f.hex_dd.Def_EisertEntQIT_ModifiedREE_Basic
import Definitions.hex_51.hex_f4.Def_EisertEntQIT_ModifiedREE_Measures

namespace EisertEntQIT.ModifiedREE

open WildeQIT

/-- **Proposition 2.8** (Eisert, *Entanglement in Quantum Information Theory*,
arXiv:quant-ph/0610253v1, Proposition 2.8, p. 32, PDF 42): "`E_1` is fully additive."

Full additivity (2.48), p. 31: `E_1(σ ⊗ ρ) = E_1(σ) + E_1(ρ)` for every state `σ` on
`H_A^{(1)} ⊗ H_B^{(1)}` and every state `ρ` on `H_A^{(2)} ⊗ H_B^{(2)}`, where `σ ⊗ ρ` is a state of
`(H_A^{(1)} ⊗ H_A^{(2)}) ⊗ (H_B^{(1)} ⊗ H_B^{(2)})` (Alice holds both `A` systems, Bob both `B`
systems, Fig. 2.1). `E_1` is (2.42) at `μ = 1`, `E_1(σ) = min_{ρ ∈ D_σ(H)} S(ρ‖σ)`; the sum is in
`[0, +∞]`. -/
theorem proposition_2_8 {a₁ b₁ a₂ b₂ : Type} [Fintype a₁] [DecidableEq a₁] [Fintype b₁]
    [DecidableEq b₁] [Fintype a₂] [DecidableEq a₂] [Fintype b₂] [DecidableEq b₂]
    (σ : Matrix (a₁ × b₁) (a₁ × b₁) ℂ) (ρ : Matrix (a₂ × b₂) (a₂ × b₂) ℂ)
    (hσ : IsDensityOperator σ) (hρ : IsDensityOperator ρ) :
    muRelEnt 1 (tensorAcross σ ρ) = muRelEnt 1 σ + muRelEnt 1 ρ := by sorry

end EisertEntQIT.ModifiedREE
