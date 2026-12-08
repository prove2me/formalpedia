-- Prove2me | Theorems.hex_13.hex_9c.Thm_CatalyticQEC_proposition_5_1
-- name    : CatalyticQEC.proposition_5_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:26.575485+00:00
-- url     : https://prove2.me/theorems/139cb86e-d165-5dfb-b295-7f89e7e89ff0
-- title:
--   Proposition 5.1 — an [n, k]₄ code correcting S gives an [n, k; n]₄ EACEC code correcting S
-- statement:
--   Let $\mathcal C$ be an $\mathbb F_4$-linear code of length $n$ and dimension $k$ that corrects $S\subseteq(\mathbb F_4)^n$. Then there are unitaries $E_m$ on $n$ qubits ($m\in(\mathbb F_4)^k$), applied by Alice to her halves of $|\Phi\rangle^{\otimes n}$, and a POVM $\{M_m\}$ of Bob on the $2n$ qubits such that for every message $m$ and every $c\in S$, $\mathrm{Tr}\big(M_m\,(N_{\gamma(c)}E_m\otimes I)|\Phi\rangle\langle\Phi|^{\otimes n}(N_{\gamma(c)}E_m\otimes I)^\dagger\big)=1$.
--
--   Differences from the source:
--   - reading: "an [n, k; n]_4 EACEC code which corrects the same error set" → Alice's unitaries on her n ebit halves and Bob's POVM decode every message with probability 1 after every Pauli error N_{γ(c)}, c ∈ S; reason: the paper's proof gives exactly this protocol; the "easy modification of Theorem 2.1" to channels supported in S is not part of the proposition
--   - reading: an [n, k]_4 code which corrects all such c / corrects the error set S → Cq : Submodule F4 (Fin n → F4) of dimension k with ClassCorrects Cq S (distinct elements of S never differ by a codeword); reason: the classical notion used in Prop. 5.1 and Sec. 5.2
--   - encoding: F4 = {0, 1, ω, ω̄} with the tables of pp. 17-18, γ by its table → F4 = GaloisField 2 2, ω a root of x²+x+1, ω̄ = ω², γ(a) = (Tr(ωa) | Tr(ω̄a)), Tr a = a + a²; reason: the formula reproduces the table of γ on p. 17 (0→00, ω̄→01, 1→11, ω→10); either root of x²+x+1 gives an isomorphic presentation
-- source:
--   arXiv:quant-ph/0608027v2, Proposition 5.1, p. 21

import Mathlib
import Definitions.hex_63.hex_02.Def_CatalyticQEC_Symplectic
import Definitions.hex_a1.hex_e0.Def_CatalyticQEC_Pauli
import Definitions.hex_52.hex_e7.Def_CatalyticQEC_Channels
import Definitions.hex_2a.hex_6f.Def_CatalyticQEC_Codes
import Definitions.hex_07.hex_15.Def_CatalyticQEC_F4

/-!
Brun, Devetak, Hsieh, *Catalytic quantum error correction*, arXiv:quant-ph/0608027v2, Proposition 5.1 (p. 21).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker ComplexOrder

namespace CatalyticQEC

/-- **Proposition 5.1** (p. 21). If an `F₄`-linear `[n, k]₄` code corrects the error set `S ⊆ (F₄)ⁿ`, there is
an `[n, k; n]₄` EACEC code correcting `S`: unitaries `E_m` applied by Alice to her halves of `n` ebits
(`m ∈ (F₄)^k`) and a POVM `{M_m}` of Bob on the `2n` qubits that identifies `m` with certainty after every
Pauli error `N_{γ(c)}`, `c ∈ S`, on the channel qubits. -/
theorem proposition_5_1 {n k : ℕ} (Cq : Submodule F4 (Fin n → F4)) (hk : Module.finrank F4 Cq = k)
    (S : Set (Fin n → F4)) (hS : ClassCorrects Cq S) :
    ∃ (E : (Fin k → F4) → Matrix (Bits (Fin n)) (Bits (Fin n)) ℂ)
      (M : (Fin k → F4) → Matrix (Bits (Fin n) × Bits (Fin n)) (Bits (Fin n) × Bits (Fin n)) ℂ),
      (∀ m, E m ∈ Matrix.unitaryGroup (Bits (Fin n)) ℂ) ∧ (∀ m, (M m).PosSemidef) ∧ ∑ m, M m = 1 ∧
      ∀ m, ∀ c ∈ S,
        trace (M m * conjMap ((pauliN (gammaVec c) * E m) ⊗ₖ (1 : Matrix (Bits (Fin n)) (Bits (Fin n)) ℂ))
          (ebitState (Fin n))) = 1 := by sorry

end CatalyticQEC
