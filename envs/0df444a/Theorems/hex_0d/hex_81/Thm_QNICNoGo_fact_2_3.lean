-- Prove2me | Theorems.hex_0d.hex_81.Thm_QNICNoGo_fact_2_3
-- name    : QNICNoGo.fact_2_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:21.122487+00:00
-- url     : https://prove2.me/theorems/0d819134-cda6-5762-8ef4-7c9e56f4a1ff
-- title:
--   Fact 2.3: rejection and acceptance branches of $\mathrm{Dec}_k$ (corrected: invalid ciphertexts decrypt to $\bot$)
-- statement:
--   Let $(\mathrm{Gen},\mathrm{Enc},\mathrm{Dec})$ be a SKQES in canonical form and $\Pi_\bot$ the projector onto $\bot$ in $M\oplus\bot$. For every key $k$ and operator $\rho$ on the ciphertext register,
--   $$\Pi_\bot\,\mathrm{Dec}_k(\rho)\,\Pi_\bot=\mathrm{Dec}_k((1-\Pi_k)\rho(1-\Pi_k)),\qquad (1-\Pi_\bot)\,\mathrm{Dec}_k(\rho)\,(1-\Pi_\bot)=\mathrm{Dec}_k(\Pi_k\rho\Pi_k).$$
--   The rejecting and accepting outputs of decryption are the decryptions of the invalid and valid parts of the ciphertext; this is used to write the counterexample verifier and the hybrids of Sections 4 and 5.
--
--   Differences from the source:
--   - correction: canonical form with rejection map R_k : L(C) → L(M) (Lemma 2.2, p. 11) → R_k(ϱ) = Tr[ϱ]|⊥⟩⟨⊥|, so invalid ciphertexts decrypt to ⊥; reason: as printed the fact is false: M = T = one qubit, U_k = 1, |ψ(k,r)⟩ = |0⟩, R_k(ϱ) = Tr[ϱ]|0⟩⟨0|_M is an SKQES (Definition 2.6, exact correctness) in the printed canonical form, and for ρ = |0⟩⟨0|_M ⊗ |1⟩⟨1|_T the left side of the first identity is 0 while the right side is |0⟩⟨0|_M (DISPROOF.md); the fact itself, V_k on p. 21 ("Reject if the outcome is Π_⊥") and Γ^rej use ⊥-valued rejection, and R_k = Tr[·]|⊥⟩⟨⊥| is the only trace-preserving rejection map for which the fact holds. Excluded: decryptions that output a message on invalid ciphertexts
--   - reading: an SKQES (Gen, Enc, Dec) → an SKQES given by its canonical-form data (Lemma 2.2): Gen, p_k, U_k, orthonormal tags, with invalid ciphertexts decrypted to ⊥ (R_k(ϱ) = Tr[ϱ]|⊥⟩⟨⊥|, the correction recorded on Fact 2.3); reason: every SKQES has this form by Lemma 2.2 ([AGM18], quoted); Sections 4–5 use the scheme only through it, and their arguments (Fact 2.3, Γ^rej, the verifier V_k of p. 21) use that invalid ciphertexts decrypt to ⊥
-- source:
--   Spooner, Tromanhauser, On Removing Interaction from Quantum Proofs, arXiv:2609.38387v1, Fact 2.3, p. 11

import Definitions.hex_37.hex_03.Def_QNICNoGo_SKQES

set_option autoImplicit false

open scoped Matrix ComplexOrder

namespace QNICNoGo

/-- **Fact 2.3** (p. 11). For a SKQES in canonical form,
`Π_⊥ Dec_k(ρ) Π_⊥ = Dec_k((1 − Π_k)ρ(1 − Π_k))` and `(1 − Π_⊥) Dec_k(ρ) (1 − Π_⊥) = Dec_k(Π_k ρ Π_k)`. -/
theorem fact_2_3 {K R M T : ℕ → Type} [∀ n, Fintype (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (R n)] [∀ n, DecidableEq (R n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    (Q : CanonQES K R M T) (n : ℕ) (k : K n) (ρ : Matrix (M n × T n) (M n × T n) ℂ) :
    CanonQES.botProj (M n) * Q.decK n k ρ * CanonQES.botProj (M n) =
        Q.decK n k ((1 - Q.projK n k) * ρ * (1 - Q.projK n k)) ∧
      (1 - CanonQES.botProj (M n)) * Q.decK n k ρ * (1 - CanonQES.botProj (M n)) =
        Q.decK n k (Q.projK n k * ρ * Q.projK n k) := by sorry

end QNICNoGo
