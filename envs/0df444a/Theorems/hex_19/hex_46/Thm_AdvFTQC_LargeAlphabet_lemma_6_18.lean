-- Prove2me | Theorems.hex_19.hex_46.Thm_AdvFTQC_LargeAlphabet_lemma_6_18
-- name    : AdvFTQC.LargeAlphabet.lemma_6_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T09:04:22.209469+00:00
-- url     : https://prove2.me/theorems/1946f89d-bb9c-5239-99e7-354d06c491a8
-- title:
--   Lemma 6.18 — a mending identity gadget between any two working codes of $\mathcal D'$, independent of $\lambda_{\rm run}$ and of the bad sets
-- statement:
--   For every $D_{\rm in},D_{\rm out}\in\mathcal D'(q,u,n,k,\lambda_{\rm run})$ there is a quantum circuit $\mathcal Q$ using space $|N'|\le O(n)^u$, time $T\le O(u^2n^2)$ and gate set $\{CX_*,\mathrm{Init}_*,CF_*\}$ such that $(\mathcal Q,\mathcal E_{\rm run}=2^{N'}|^{\sqcup T}_{\ge\lambda_{\rm run}},D_{\rm in},D_{\rm out})$ is a mending fault-tolerant gadget for the $\bar b\,k^u$-qudit identity channel $\bar{\mathcal O}=I_{[\bar b]\times[k]^u}$. Furthermore, $\mathcal Q$ does not depend on $\lambda_{\rm run}$ or on the families of bad sets for $D_{\rm in},D_{\rm out}$.
--
--   (Standing assumptions of Section 6.3: $u,n,k,q$ as in Theorem 6.1, $\mathcal C^*$ suitable for fault tolerance with parameters $(q,u,n,k,d_i=(n/8)^i)$, $\bar b=2\cdot4^u$, $\lambda_{\rm run}\in[0,\bar\lambda_{\rm run}]$.)
--
--   **Formalization Note** $O(n)^u$ and $O(u^2n^2)$ are $(Cn)^u$ and $Cu^2n^2$ with one constant $C>0$ depending only on $\eta$ (chosen right after $\eta$). The circuit is chosen from the codes $(C_{\rm in},\mathrm{Enc}_{\rm in}),(C_{\rm out},\mathrm{Enc}_{\rm out})\in\mathcal B'$ only, before $\lambda_{\rm run}\in[0,\bar\lambda_{\rm run}]$ and the thresholds $\lambda_{\rm in},\lambda_{\rm out}\in[\lambda_{\min},\lambda_{\max}]$ of the bad sets.
--
--   Differences from the source:
--   - generalization: C^*(q, u, n, k) the family given by (the proof of) Lemma 6.7, fixed for Section 6.3 → any family C^* = (𝒞 i)_i suitable for fault tolerance with parameters (q, u, n, k, d_i = (n/8)^i) (IsSuitableFT 𝒞 (dPar n)); reason: the family of Lemma 6.7 is suitable, so this specializes to the source; Lean cannot name the construction inside a proof, and Section 6.1 introduces Definition 6.5 as the criteria sufficient for the protocol
--   - reading: µ(u, n, d_1), the filling constant of Proposition 3.3 with its absolute exponent η → µ(u, n, d_1) = (u n (n/d_1)^u)^η with d_1 = n/8 real, for every η > 0 with HasFillingBound η; reason: Proposition 3.3 only asserts that some absolute η exists; quantifying over every admissible η specializes to it (as in missions III and IV)
--   - encoding: D ∈ D'(q, u, n, k, λ_run) → D = dPrime I Cj λ with blocks Cj : [b̄] × [k]^{[u]∖I} → PCode, InBPrime 𝒞 I Cj and λ_min ≤ λ ≤ λ_max; reason: every member of D' has this form (Definition 6.15); blocks carry their own gauge register Fin g
--   - encoding: |N'| ≤ O(n)^u, T ≤ O(u²n²) → ∃ C > 0 (after η, before all other quantifiers) with |N'| ≤ (Cn)^u and T ≤ C u² n²; reason: uniform constant
--   - reading: Q does not depend on λ_run or on the families of bad sets for D_in, D_out → ∃ Q after the codes of D_in, D_out and before ∀ λ_run ∈ [0, λ̄_run] and ∀ λ_in, λ_out ∈ [λ_min, λ_max]; reason: the bad sets of members of D' are determined by these thresholds
--   - encoding: a quantum circuit Q using space |N'| and time T → existential finite qudit type N', postselection coordinates M, time T : ℕ and Q : Circuit F N' I O M T; space is Fintype.card N'; reason: Lean convention for 'there is a circuit' (as in missions I-IV)
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 6.18, p. 75

import Mathlib
import Definitions.hex_a0.hex_f9.Def_AdvFTQC_LargeAlphabet_WorkingCodes

open scoped BigOperators Matrix ENNReal

namespace AdvFTQC.LargeAlphabet

/-- **Lemma 6.18** (switching between working codes; arXiv:2608.16857v2, p. 75). Let `η > 0` be an
exponent for which Proposition 3.3 holds. There is a constant `C` (depending only on `η`) such that
the following holds. Let `u, n, k, q` as in Theorem 6.1 (`u ≥ 4`, `n ≥ 8`, `k ≤ n/8`,
`q = q₀^{∏_i n'_i}` with `q₀ ≥ n` a prime power, `n'_i ≥ n`) and `C^*` a family suitable for fault
tolerance with parameters `(q, u, n, k, d_i = (n/8)^i)`. For every `D_in, D_out ∈ D'(q, u, n, k, λ_run)`
(Definition 6.15) there is a quantum circuit `Q` using space `|N'| ≤ (Cn)^u`, time `T ≤ C u² n²` and
gate set `{CX*, Init*, CF*}` such that `(Q, E_run = 2^{N'}|^{⊔T}_{≥λ_run}, D_in, D_out)` is a mending
fault-tolerant gadget for the `b̄ k^u`-qudit identity channel `Ō = I_{[b̄]×[k]^u}`. Furthermore, `Q`
does not depend on `λ_run` or on the families of bad sets of `D_in`, `D_out`: `Q` depends only on the
codes `(C_in, Enc_in), (C_out, Enc_out) ∈ B'` and works for every `λ_run ∈ [0, λ̄_run]` and every
`λ_in, λ_out ∈ [λ_min, λ_max]`. -/
theorem lemma_6_18 : ∀ (η : ℝ), 0 < η → HasFillingBound η → ∃ C : ℝ, 0 < C ∧
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F]
      (u n k : ℕ), 4 ≤ u → 8 ≤ n → 8 * k ≤ n →
    ∀ (q₀ : ℕ), IsPrimePow q₀ → n ≤ q₀ →
    ∀ (n' : Fin u → ℕ), (∀ i, n ≤ n' i) → Fintype.card F = q₀ ^ ∏ i, n' i →
    ∀ (𝒞 : Fin u → Set (EncodedCode F (Fin n) (Fin k) Empty)), IsSuitableFT 𝒞 (dPar n) →
    ∀ (Iin : Finset (Fin u)) (Cin : JIdx u k Iin → PCode F ↥Iin n k), InBPrime 𝒞 Iin Cin →
    ∀ (Iout : Finset (Fin u)) (Cout : JIdx u k Iout → PCode F ↥Iout n k), InBPrime 𝒞 Iout Cout →
      ∃ (N' : Type) (_ : Fintype N') (_ : DecidableEq N') (M : Type) (T : ℕ)
        (Q : Circuit F N' (Σ _ : JIdx u k Iin, ↥Iin → Fin n) (Σ _ : JIdx u k Iout, ↥Iout → Fin n)
          M T),
        Q.UsesGateSet IsCXInitCF ∧ (Fintype.card N' : ℝ) ≤ (C * n) ^ u ∧
        (T : ℝ) ≤ C * (u : ℝ) ^ 2 * (n : ℝ) ^ 2 ∧
        ∀ lamRun : ℝ, 0 ≤ lamRun → lamRun ≤ lamBarRun η u n →
        ∀ lamIn lamOut : ℝ, lamMin η u n lamRun ≤ lamIn → lamIn ≤ lamMax u n →
          lamMin η u n lamRun ≤ lamOut → lamOut ≤ lamMax u n →
          IsMending Q (badPow (atLeast (allSubsets N') lamRun) T) (dPrime Iin Cin lamIn)
            (dPrime Iout Cout lamOut) {LinearMap.id} := by sorry

end AdvFTQC.LargeAlphabet
