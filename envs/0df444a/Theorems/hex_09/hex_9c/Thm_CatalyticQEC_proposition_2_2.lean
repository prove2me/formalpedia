-- Prove2me | Theorems.hex_09.hex_9c.Thm_CatalyticQEC_proposition_2_2
-- name    : CatalyticQEC.proposition_2_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:11.606173+00:00
-- url     : https://prove2.me/theorems/099ccee6-a215-517f-9208-90d7ac7d8bfa
-- title:
--   Proposition 2.2 — the canonical code U₀ with a suitable decoder D₀ corrects S₀ for all α, β
-- statement:
--   For all $k,\ell,c$ and all functions $\alpha,\beta:(\mathbb Z_2)^\ell\times(\mathbb Z_2)^c\times(\mathbb Z_2)^c\to(\mathbb Z_2)^k$ there is a CPTP decoder $D_0$ (from Alice's $n=k+\ell+c$ qubits and Bob's $c$ qubits to $k$ qubits) such that, for every error $u=(\alpha(a,a_1,a_2),b,a_2|\beta(a,a_1,a_2),a,a_1)\in S_0$ ($a,b\in(\mathbb Z_2)^\ell$, $a_1,a_2\in(\mathbb Z_2)^c$), $D_0\circ(\hat N_u\otimes\mathrm{id}_B)\circ(\hat U_0\otimes\mathrm{id}_B)\circ\hat U_{\mathrm{app}}=\mathrm{id}^{\otimes k}$, where $U_0$ appends $|0\rangle^{\otimes\ell}$ between the message and Alice's ebit halves.
--
--   Differences from the source:
--   - encoding: Alice's n = k + ℓ + c qubits (message, ancilla |0⟩^{⊗ℓ}, ebit halves) and Bob's c qubits → Alice's qubits labelled Fin k ⊕ Fin ℓ ⊕ Fin c in this order, Bob's Fin c, ebit j pairs Alice's ebit half j with Bob's qubit j; reason: Lean convention for the register layout of p. 12; same code
--   - encoding: CPTP maps and identities of superoperators D ∘ N ∘ Û = id → CPTP = finite Kraus representation with Σ K†K = 1; superoperators as functions on all matrices, identities as function equalities; reason: every CPTP map on finite-dimensional spaces has a finite Kraus representation; maps are linear, so equality on all matrices is equality on states
-- source:
--   arXiv:quant-ph/0608027v2, Proposition 2.2, p. 12

import Mathlib
import Definitions.hex_63.hex_02.Def_CatalyticQEC_Symplectic
import Definitions.hex_a1.hex_e0.Def_CatalyticQEC_Pauli
import Definitions.hex_52.hex_e7.Def_CatalyticQEC_Channels
import Definitions.hex_2a.hex_6f.Def_CatalyticQEC_Codes

/-!
Brun, Devetak, Hsieh, *Catalytic quantum error correction*, arXiv:quant-ph/0608027v2, Proposition 2.2 (p. 12).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

namespace CatalyticQEC

/-- **Proposition 2.2** (p. 12). For all `α, β : (Z₂)^ℓ × (Z₂)^c × (Z₂)^c → (Z₂)^k`, the canonical code
`U_0` (append `|0⟩^{⊗ℓ}` to the message and Alice's `c` ebit halves) with a suitable CPTP decoder `D_0`
corrects every error of `S_0 = {(α(a,a₁,a₂), b, a₂ | β(a,a₁,a₂), a, a₁)}`:
`D_0 ∘ (N̂_u ⊗ id_B) ∘ (Û_0 ⊗ id_B) ∘ Û_app = id^{⊗k}` for all `u ∈ S_0`. -/
theorem proposition_2_2 (k ℓ c : ℕ)
    (α β : (Fin ℓ → ZMod 2) × (Fin c → ZMod 2) × (Fin c → ZMod 2) → (Fin k → ZMod 2)) :
    ∃ D : Superop (Bits (CanonReg k ℓ c) × Bits (Fin c)) (Bits (Fin k)),
      IsCPTP D ∧ ∀ u ∈ S0 α β, CorrectsPauliError (canonEnc k ℓ c) D u := by sorry

end CatalyticQEC
