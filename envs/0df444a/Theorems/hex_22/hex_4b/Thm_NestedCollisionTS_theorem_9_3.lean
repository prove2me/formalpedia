-- Prove2me | Theorems.hex_22.hex_4b.Thm_NestedCollisionTS_theorem_9_3
-- name    : NestedCollisionTS.theorem_9_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:17:00.353478+00:00
-- url     : https://prove2.me/theorems/224bc22a-5e6c-5e65-8bcc-a2498bffff05
-- title:
--   Theorem 9.3 — space-S quantum algorithms have sum-{y_H} ℓ-tuple capacity Õ(S^{2ℓ+2} T² N^{−2/(ℓ+1)})
-- statement:
--   **Theorem 9.3** (arXiv:2602.23763v3, p. 54). Let $H:[M]\to[N]$ and $G:[M]^\ell\to[N_0]$ be random oracles. Take any $\{y_H\}$ and any uniform quantum algorithm $\mathcal A$ with space $S$, $T$ queries to $H$ and $T$ $\mathsf{HaO}$ queries to $G$, where $S=\Omega(\log N)$ and $S=O(N^{1/((\ell+1)(2\ell+1))})$. Then its sum-$\{y_H\}$ $\ell$-tuple capacity is $K_{\{y_H\}}(\mathcal A)=\tilde O(S^{2\ell+2}T^2N^{-2/(\ell+1)})$.
--
--   Lean: $N=2^n$ and $N_0=2^{n_0}$, and the $\tilde O$ hides only the factor $n_0$ (proof, p. 63). $\ell\ge1$ and $c_M,c_{lo},c_{hi}>0$ are fixed first ($M\le N^{c_M}$), then $C$ and $N_*$.
--
--   Differences from the source:
--   - encoding: "S = Ω(log N)", "S = O(N^{1/((ℓ+1)(2ℓ+1))})", M = poly(N) and the Õ → ∀ c_M c_lo c_hi, ∃ C N_*: M ≤ N^{c_M}, c_lo log N ≤ S ≤ c_hi N^{1/((ℓ+1)(2ℓ+1))}; Õ(X) = C·n₀·X; reason: standing asymptotic convention of the plan (BRIEF standing assumption 1)
--   - generalization: space S = the S qubits of XUW; between queries a unitary across XUW and a fresh ancilla A_t that is then discarded (p. 52); a final computational-basis measurement of XUW → a working register Q with |Q| ≤ 2^S; between queries any quantum channel (Kraus operators) on Q; each query reads x and u from Q through a port Q ≃ (X × U × W) ⊕ Z (identity on ill-formed queries); output decoded from the final measurement of Q; reason: an S-qubit register is Q = {0,1}^S and fresh-ancilla-unitary-discard steps are exactly channels (Stinespring); the model contains the paper's algorithms
--   - reading: Y_H = "the set of ℓ-tuples with sum y_H" (Definition 9.2, Figure 10); Figure 4 step 5(b) requires "valid and has sum y_H" → Y_H = valid ℓ-tuples with H-sum y_H everywhere; reason: Claim 9.5 equates the two games, so one set must be used; valid tuples are the objects of Definition 6.1 and of Figure 4
--   - encoding: N = 2^n, N₀ = 2^{n₀} for the quantum oracles (pp. 14, 53) → H : Fin M → Fin (2^n), G : (Fin ℓ → Fin M) → Fin (2^{n₀}), xor and ⟨·,·⟩ through BitVec; reason: the paper's convention; same instances
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Theorem 9.3, p. 54

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_70.hex_c3.Def_NestedCollisionTS_Models
import Definitions.hex_cf.hex_84.Def_NestedCollisionTS_Compressed
import Definitions.hex_a9.hex_9a.Def_NestedCollisionTS_Advice
import Definitions.hex_64.hex_57.Def_NestedCollisionTS_Capacity

set_option autoImplicit false

open NestedCollisionTS

namespace NestedCollisionTS

/-- **Theorem 9.3** (arXiv:2602.23763v3, p. 54). Let `H : [M] → [N]`, `G : [M]^ℓ → [N₀]` be two
random oracles. For any `{y_H}` and any uniform quantum algorithm `𝒜` with space `S`, `T` queries
to `H` and `T` `HaO` queries to `G`, the sum-`{y_H}` `ℓ`-tuple capacity `K_{y_H}(𝒜)` is upper
bounded by `Õ(S^{2ℓ+2} T² N^{-2/(ℓ+1)})` if `S = Ω(log N)` and `S = O(N^{1/((ℓ+1)(2ℓ+1))})`.

Reading: `N = 2^n`, `N₀ = 2^{n₀}`; `Õ` hides only the factor `n₀ = log N₀` (proof, p. 63); `ℓ ≥ 1`
and `c_M, c_lo, c_hi > 0` fixed first (`M ≤ N^{c_M}`, `M = poly(N)` as used on p. 63); `C > 0` and
`N_*` depend only on them. -/
theorem theorem_9_3 (l : ℕ) (hl : 1 ≤ l) (cM clo chi : ℝ) (hcM : 0 < cM) (hclo : 0 < clo)
    (hchi : 0 < chi) :
    ∃ C : ℝ, 0 < C ∧ ∃ Nstar : ℕ, ∀ n n0 M : ℕ, Nstar ≤ 2 ^ n → (M : ℝ) ≤ ((2 : ℝ) ^ n) ^ cM →
      ∀ S T : ℕ, clo * Real.log ((2 : ℝ) ^ n) ≤ S →
        (S : ℝ) ≤ chi * ((2 : ℝ) ^ n) ^ ((1 : ℝ) / (((l : ℝ) + 1) * (2 * l + 1))) →
      ∀ (yH : (Fin M → Fin (2 ^ n)) → Fin (2 ^ n)) (A : USpaceAlg M l n n0),
        Fintype.card A.Q ≤ 2 ^ S → numH A.prog ≤ T → numG A.prog ≤ T →
        capacity yH A.q0 A.prog ≤
          C * n0 * (S : ℝ) ^ (2 * l + 2) * (T : ℝ) ^ 2 *
            ((2 : ℝ) ^ n) ^ (-(2 : ℝ) / ((l : ℝ) + 1)) := by sorry

end NestedCollisionTS
