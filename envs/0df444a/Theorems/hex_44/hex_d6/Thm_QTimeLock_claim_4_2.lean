-- Prove2me | Theorems.hex_44.hex_d6.Thm_QTimeLock_claim_4_2
-- name    : QTimeLock.claim_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:58.27084+00:00
-- url     : https://prove2.me/theorems/44d67ca0-e4d4-5d69-be0d-62494dd00427
-- title:
--   Claim 4.2 — actual vs. ideal Grover search: $\|(G_i^g-\tilde G_i^g)|\Phi_i\rangle\|\le\sqrt{W_i}$
-- statement:
--   Fix $\lambda$, $T$, the generation data $(a_i,x_i)_{i\in[\lambda]}$ and the oracles, and let $i\in[\lambda]$. Let $z_i=H_i(a_i,x_i)$, $|\psi_i\rangle=U_{C(a_i)}|x_i\rangle$, $|\Phi_i\rangle=|\mathrm{Init}\rangle_{A_i}\otimes|\psi_i\rangle_{B_i}$, $g=\lceil T/2\rceil-1$ and $\theta=\pi/(4g+2)$. Let
--   $$G_i=(R_{\mathrm{Init}}\otimes I_{B_i})R_{i,z_i},\qquad \tilde G_i=(R_{\mathrm{Init}}R_i)\otimes I_{B_i},\qquad R_i=I-2|a_i\rangle\langle a_i| ,$$
--   be the actual and the ideal Grover iterations. Define
--   $$W_i:=\sum_{a\in\{0,1\}^k,\ a\neq a_i}\big\|\Pi_{i,a,z_i}U_{C(a)}^\dagger|\psi_i\rangle\big\|^2 .$$
--   Then
--   $$\big\|(G_i^g-\tilde G_i^g)|\Phi_i\rangle\big\|\ \le\ \sqrt{W_i}.$$
--
--   The ideal search finds $(a_i,x_i)$ with certainty, so this bound controls the failure probability of the actual solver in the proof of Lemma 4.1.
--
--   Differences from the source:
--   - generalization: C_{λ,k}, an [n,k,d]-code with an efficient encoding algorithm (footnote 4: the repetition code) → any injective linear encoder 𝔽₂ᵏ → 𝔽₂^{λk} whose image is a [λk, k, λ]-code (IsCodeEncoder), required for λ ≥ 1; at λ = 0 the encoder is an arbitrary linear map; reason: the footnote-4 repetition encoder (repEnc) is such an encoder for every λ ≥ 1, so the statement specializes to the instantiated construction; every linear code is encoded by its generator matrix in O(nk) bit operations, so the parenthetical excludes no linear code; for λ = 0 and k ≥ 1 no [0, k, 0]-code exists, so requiring one would make the hypothesis unsatisfiable
--   - encoding: k(T) = 2⌊log₂(T+1)⌋ − 2 and g = ⌈T/2⌉ − 1 (undefined at T = 0, where k = −2) → natural-number truncation, so k(0) = 0 = k(1) and g(0) = 0 = g(1): T = 0 is treated as T = 1; reason: only the undefined case T = 0 is affected; all T ≥ 1 are unchanged
--   - encoding: H_{i,λ}: {0,1}* → {0,1}^λ and F: {0,1}* → {0,1} → H_i on {0,1}^k × {0,1}^n and F on ({0,1}^k × {0,1}^n)^λ, uniform on the finite function space; reason: the construction only evaluates these inputs; answers elsewhere are independent uniform values an adversary can sample itself
-- source:
--   Ananth, Lin, Quantum Time-Lock Puzzles in the Quantum Random Oracle Model, arXiv:2609.38894v1, p. 14, Claim 4.2 (proof of Lemma 4.1)

import Mathlib
import Definitions.hex_b7.hex_72.Def_QTimeLock_Construction

set_option autoImplicit false

open scoped Matrix ComplexOrder

namespace QTimeLock

/-- **Claim 4.2** (arXiv:2609.38894v1, proof of Lemma 4.1, p. 14). Fix `λ`, `T`, the generation data
`(aᵢ, xᵢ)`, the oracles, and `i ∈ [λ]`; let `zᵢ = H_i(aᵢ, xᵢ)`, `|ψᵢ⟩ = U_{C(aᵢ)}|xᵢ⟩`,
`|Φᵢ⟩ = |Init⟩ ⊗ |ψᵢ⟩`, `g = ⌈T/2⌉ − 1`, `θ = π/(4g + 2)`, `Gᵢ = (R_Init ⊗ I)R_{i,zᵢ}` and
`G̃ᵢ = (R_Init Rᵢ) ⊗ I`. With `Wᵢ := ∑_{a ≠ aᵢ} ‖Π_{i,a,zᵢ} U_{C(a)}^† |ψᵢ⟩‖²`,
`‖(Gᵢ^g − G̃ᵢ^g)|Φᵢ⟩‖ ≤ √Wᵢ`. -/
theorem claim_4_2 (lam T : ℕ)
    (enc : (Fin (kOf T) → ZMod 2) →ₗ[ZMod 2] (Fin (lam * kOf T) → ZMod 2))
    (henc : IsCodeEncoder enc lam) (H : OracleFn (constrSpec lam (kOf T)))
    (a : Fin lam → Fin (kOf T) → ZMod 2) (x : Fin lam → Fin (lam * kOf T) → ZMod 2) (i : Fin lam) :
    vnorm ((Gactual enc (thetaOf T) H i (Hcall H i (a i) (x i)) ^ gOf T -
          Gideal (kOf T) (lam * kOf T) (thetaOf T) (a i) ^ gOf T) *ᵥ
        PhiVec (thetaOf T) (token enc (a i) (x i))) ≤
      Real.sqrt (∑ b ∈ Finset.univ.filter (fun b => b ≠ a i),
        vnorm (tagProj H i (Hcall H i (a i) (x i)) b *ᵥ
          ((hadU (enc b))ᴴ *ᵥ token enc (a i) (x i))) ^ 2) := by sorry

end QTimeLock
