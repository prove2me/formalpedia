-- Prove2me | Theorems.hex_2b.hex_d8.Thm_EisertEntQIT_ModifiedREE_proposition_2_6
-- name    : EisertEntQIT.ModifiedREE.proposition_2_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:09:05.215538+00:00
-- url     : https://prove2.me/theorems/2bd8a01f-58eb-5c09-b69a-1ecc0413ecff
-- title:
--   Proposition 2.6 — $E_G(\sigma)=\min_{\rho\in\mathcal C_\sigma(\mathcal H)}S(\sigma\|\rho)$ is an entanglement monotone when $\sigma\mapsto\mathcal C_\sigma(\mathcal H)$ satisfies (2.39)–(2.40)
-- statement:
--   Let $\mathcal H=\mathbb C^N\otimes\mathbb C^N$ and let $\Phi:\sigma\mapsto\mathcal C_\sigma(\mathcal H)$ (2.38) map states $\sigma\in\mathcal S(\mathcal H)$ to nonempty compact sets $\mathcal C_\sigma(\mathcal H)\subset\mathcal S(\mathcal H)$. Suppose that
--   $$A\rho A^\dagger/\operatorname{tr}[A\rho A^\dagger]\in\mathcal C_{A\sigma A^\dagger/\operatorname{tr}[A\sigma A^\dagger]}(\mathcal H)\qquad(2.39)$$
--   $$\lambda\rho_1+(1-\lambda)\rho_2\in\mathcal C_{\lambda\sigma_1+(1-\lambda)\sigma_2}(\mathcal H)\qquad(2.40)$$
--   for all states $\sigma,\sigma_1,\sigma_2$, all $\rho\in\mathcal C_\sigma(\mathcal H)$, $\rho_1\in\mathcal C_{\sigma_1}(\mathcal H)$, $\rho_2\in\mathcal C_{\sigma_2}(\mathcal H)$, all $\lambda\in[0,1]$, and all local operators $A=A'\otimes1$ and $A=1\otimes A'$ with $A':\mathbb C^N\to\mathbb C^N$ (whenever both normalizations are nonzero). Then
--   $$E_G(\sigma)=\min_{\rho\in\mathcal C_\sigma(\mathcal H)}S(\sigma\|\rho)\qquad(2.41)$$
--   is an entanglement monotone: conditions (i)–(iii), with values in $[0,+\infty]$.
--
--   The sets $\mathcal D_\sigma(\mathcal H)$ and $\mathcal P_\sigma(\mathcal H)$ of Proposition 2.4, and the constant maps $\mathcal D(\mathcal H)$, $\mathcal P(\mathcal H)$, are instances.
--
--   Differences from the source:
--   - encoding: S(σ‖ρ) = tr[σ(log₂σ − log₂ρ)], +∞ when supp σ ⊄ supp ρ → the published WildeQIT.QMemory.qRelEntropy σ ρ (base 2, EReal, ⊤ unless ker ρ ⊆ ker σ); reason: same functional on states; the +∞ convention is the one the book uses for E_1 (p. 33)
--   - encoding: min over C_σ(H) → infimum (⨅) in EReal; reason: the book's minima are attained (compact sets, lower semicontinuous S), so the minimum and the infimum coincide; the infimum of an empty set is +∞ and does not occur for states
--   - encoding: H = ℂ^N ⊗ ℂ^N, states S(H) → matrices indexed by Fin N × Fin N (Alice first), states = WildeQIT.IsDensityOperator (PSD, trace one); reason: Lean convention for finite-dimensional systems; same instances
--   - reading: Φ maps states on compact sets C_σ(H) ⊂ S(H) and E_G(σ) = min_{ρ∈C_σ(H)} S(σ‖ρ) → hypothesis hC_nonempty: C σ is nonempty for every state σ; reason: the minimum in (2.41) presupposes a nonempty set; without it the constant map C_σ = ∅ satisfies every printed hypothesis vacuously and E_G = +∞ violates (i)
--   - reading: the sentence before the proposition: "Let C_σ(H) be a compact and convex subset of P(H)" → no convexity and no PPT requirement on C_σ(H); hC_states (C_σ(H) ⊂ S(H)) and hC_compact as in the hypotheses of the proposition itself; reason: Proposition 2.6 restates its setting as compact sets C_σ(H) ⊂ S(H); every map with convex C_σ(H) ⊂ P(H) is an instance, and condition (i) follows from nonemptiness, (2.39) and (2.40) without them (MODERATION_NOTES.md)
--   - reading: (2.39) "for all A : ℂ^N → ℂ^N" → h239A for every A ⊗ 1 and h239B for every 1 ⊗ A; reason: the proof applies (2.39) to the Kraus operators of a local measurement "performed by, say, Alice"; monotonicity (iii) concerns both parties, and A : ℂ^N → ℂ^N acts on one factor of ℂ^N ⊗ ℂ^N
--   - encoding: AρA†/tr[AρA†] ∈ C_{AσA†/tr[AσA†]}(H) → required whenever tr[AσA†] ≠ 0 and tr[AρA†] ≠ 0; reason: excludes only undefined quotients 0/0
--   - reading: condition (i): E : S(H) → ℝ → IsEntanglementMonotone allows values in [0, +∞] (EReal, with 0 ≤ E σ on states); no finiteness clause; reason: the book applies "entanglement monotone" to E_1, which "maps S(H) on ℝ ∪ {∞}" and "diverges on pure states" (p. 33, PDF 43); the proof of this proposition never checks finiteness
--   - reading: (iii) monotonicity when "one of the parties, say, Alice" performs a local generalized measurement → IsEntanglementMonotone requires (2.3) for local measurements of Alice (A ⊗ 1) and of Bob (1 ⊗ B); reason: condition (iii) concerns either party; the proofs end with "The same argument applies to the other party" (p. 28)
--   - encoding: local generalized measurement (2.2): outcomes i = 1..K, Kraus operators A_{i,j}, σ_i = ∑_j(A_{i,j}⊗1)σ(A_{i,j}⊗1)†/p_i → outcome set ι and inner index κ arbitrary finite types; postState is the zero matrix when p_i = 0 and enters with weight p_i = 0 (EReal: 0·(+∞) = 0); reason: a common inner index set is obtained by padding with zero operators; the p_i = 0 convention only fixes an undefined term of weight zero
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Proposition 2.6, p. 29

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_8f.hex_3c.Def_WildeQIT_QMemory_qRelEntropy
import Definitions.hex_5f.hex_dd.Def_EisertEntQIT_ModifiedREE_Basic
import Definitions.hex_51.hex_f4.Def_EisertEntQIT_ModifiedREE_Measures

namespace EisertEntQIT.ModifiedREE

open Matrix WildeQIT

/-- **Proposition 2.6** (Eisert, *Entanglement in Quantum Information Theory*,
arXiv:quant-ph/0610253v1, Proposition 2.6, p. 29, PDF 39): "Let `H = ℂ^N ⊗ ℂ^N` and let `Φ` be a
map `σ ↦ Φ(σ) = C_σ(H)` (2.38) mapping states `σ ∈ S(H)` on compact sets `C_σ(H) ⊂ S(H)`. If `Φ`
has the property that `AρA†/tr[AρA†] ∈ C_{AσA†/tr[AσA†]}(H)` (2.39),
`λρ₁ + (1 − λ)ρ₂ ∈ C_{λσ₁+(1−λ)σ₂}(H)` (2.40) for all `σ, σ₁, σ₂ ∈ S(H)`, for all `ρ ∈ C_σ(H)`,
`ρ₁ ∈ C_{σ₁}(H)`, `ρ₂ ∈ C_{σ₂}(H)`, and all `λ ∈ [0, 1]` and all `A : ℂ^N → ℂ^N`, then
`E_G(σ) = min_{ρ ∈ C_σ(H)} S(σ‖ρ)` (2.41) is an entanglement monotone."

`A` acts locally, as `A ⊗ 1` (Alice) or `1 ⊗ A` (Bob); (2.39) is required where both
normalizations `tr[AσA†]`, `tr[AρA†]` are nonzero. The sets `C_σ(H)` are nonempty (the minimum in
(2.41) exists). -/
theorem proposition_2_6 {N : ℕ}
    (C : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ → Set (Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ))
    (hC_states : ∀ σ, IsDensityOperator σ → ∀ ρ ∈ C σ, IsDensityOperator ρ)
    (hC_compact : ∀ σ, IsDensityOperator σ → IsCompact (C σ))
    (hC_nonempty : ∀ σ, IsDensityOperator σ → (C σ).Nonempty)
    (h239A : ∀ (σ ρ : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) (A : Matrix (Fin N) (Fin N) ℂ),
      IsDensityOperator σ → ρ ∈ C σ →
        (liftA (b := Fin N) A * σ * (liftA (b := Fin N) A)ᴴ).trace ≠ 0 →
        (liftA (b := Fin N) A * ρ * (liftA (b := Fin N) A)ᴴ).trace ≠ 0 →
        ((liftA (b := Fin N) A * ρ * (liftA (b := Fin N) A)ᴴ).trace)⁻¹ •
            (liftA (b := Fin N) A * ρ * (liftA (b := Fin N) A)ᴴ) ∈
          C (((liftA (b := Fin N) A * σ * (liftA (b := Fin N) A)ᴴ).trace)⁻¹ •
            (liftA (b := Fin N) A * σ * (liftA (b := Fin N) A)ᴴ)))
    (h239B : ∀ (σ ρ : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) (A : Matrix (Fin N) (Fin N) ℂ),
      IsDensityOperator σ → ρ ∈ C σ →
        (liftB (a := Fin N) A * σ * (liftB (a := Fin N) A)ᴴ).trace ≠ 0 →
        (liftB (a := Fin N) A * ρ * (liftB (a := Fin N) A)ᴴ).trace ≠ 0 →
        ((liftB (a := Fin N) A * ρ * (liftB (a := Fin N) A)ᴴ).trace)⁻¹ •
            (liftB (a := Fin N) A * ρ * (liftB (a := Fin N) A)ᴴ) ∈
          C (((liftB (a := Fin N) A * σ * (liftB (a := Fin N) A)ᴴ).trace)⁻¹ •
            (liftB (a := Fin N) A * σ * (liftB (a := Fin N) A)ᴴ)))
    (h240 : ∀ (σ₁ σ₂ ρ₁ ρ₂ : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) (l : ℝ),
      IsDensityOperator σ₁ → IsDensityOperator σ₂ → ρ₁ ∈ C σ₁ → ρ₂ ∈ C σ₂ → 0 ≤ l → l ≤ 1 →
        (l : ℂ) • ρ₁ + ((1 - l : ℝ) : ℂ) • ρ₂ ∈ C ((l : ℂ) • σ₁ + ((1 - l : ℝ) : ℂ) • σ₂)) :
    IsEntanglementMonotone (relEntFamily C) := by sorry

end EisertEntQIT.ModifiedREE
