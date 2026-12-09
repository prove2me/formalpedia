-- Prove2me | Theorems.hex_38.hex_de.Thm_AdvFTQC_LargeAlphabet_lemma_6_19
-- name    : AdvFTQC.LargeAlphabet.lemma_6_19
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T09:04:18.448169+00:00
-- url     : https://prove2.me/theorems/38de9b3b-0ebe-5184-9b0a-3d9c8271de2d
-- title:
--   Lemma 6.19 — mending gadgets from $D=D_1\sqcup D_2\sqcup D_3$ to $D'\in\mathcal D'$ (pad with $|0\rangle$) and back (trace out) (corrected: $\log k\to\lceil\log_2k\rceil+1$)
-- statement:
--   Let $D=D_1\sqcup D_2\sqcup D_3$ for some $D_b\in\mathcal D(q,u,n,k,\lambda_{\rm run})\cup\{\emptyset\}$, $b\in[3]$, and $K(D)=K(D_1)\sqcup K(D_2)\sqcup K(D_3)\subseteq[3]\times[k]^u$ (Definition 6.4). Let $D'\in\mathcal D'(q,u,n,k,\lambda_{\rm run})$. Then there are quantum circuits $\mathcal Q_{D\to D'}$, $\mathcal Q_{D'\to D}$, which do not depend on $\lambda_{\rm run}$, using space $|N'_{D\to D'}|,|N'_{D'\to D}|\le O(n)^u$, time $T_{D\to D'},T_{D'\to D}\le O(u^4n^2(\lceil\log_2k\rceil+1)^2)$ and gate set $\{X_*,Z_*,CX_*,CCX_*,\mathrm{Init}_*,CF_*\}$ such that:
--   1. $(\mathcal Q_{D\to D'},2^{N'_{D\to D'}}|^{\sqcup T_{D\to D'}}_{\ge\lambda_{\rm run}},D,D')$ is a mending fault-tolerant gadget for the channel $\bar{\mathcal O}_{D\to D'}(\rho)=\rho\otimes(|0\rangle\langle0|)^{\otimes[\bar b]\times[k]^u\setminus K(D)}$;
--   2. $(\mathcal Q_{D'\to D},2^{N'_{D'\to D}}|^{\sqcup T_{D'\to D}}_{\ge\lambda_{\rm run}},D',D)$ is a mending fault-tolerant gadget for the channel $\bar{\mathcal O}_{D'\to D}(\rho)=\mathrm{tr}_{[\bar b]\times[k]^u\setminus K(D)}(\rho)$.
--
--   (Standing assumptions of Section 6.3: $u,n,k,q$ as in Theorem 6.1, $\mathcal C^*$ suitable for fault tolerance with parameters $(q,u,n,k,d_i=(n/8)^i)$, $C(q,u,n,k,K)=C|_K$ for the fixed $(C,\mathrm{Enc}_C)\in\mathcal C^{[u]}$ of Definition 6.9, $\bar b=2\cdot4^u$, $\lambda_{\rm run}\in[0,\bar\lambda_{\rm run}]$.)
--
--   **Formalization Note** $D$ is given by which blocks are present, the sets $K(D_b)$ and, per present block, whether $\lambda_b=\lambda_{\max}$ or $\lambda_{\min}$; $K(D)$ is `kOfBlocks`, and $D$ is `famCode (restrictCode C₀) …`. $D'$ is `dPrime I Cj λ'`. $K(D)\subseteq[3]\times[k]^u\subseteq[\bar b]\times[k]^u$ via the first three blocks. The circuits are chosen from these data before $\lambda_{\rm run}$ (on which $\lambda_{\min}$ and the membership $\lambda'\in[\lambda_{\min},\lambda_{\max}]$ depend). $O(\cdot)$ bounds use one constant $C>0$ depending only on $\eta$ (chosen right after $\eta$).
--
--   Differences from the source:
--   - correction: T_{D→D'}, T_{D'→D} ≤ O(u⁴n² log² k) → T ≤ C u⁴ n² (⌈log₂ k⌉ + 1)²; reason: at k = 1 the printed bound is 0, but no circuit with T = 0 is a quantum circuit (Definition 3.18 needs a first time step), and with every D_b = ∅ the gadget must prepare a code state of D' (DISPROOF.md). The proof's time is O((u s)² · u²n²) with s = ⌈log₂ k⌉ + 1 from Lemma 6.11 (p. 78), which is O(u⁴n² log² k) for k ≥ 2; only k ≤ 1 changes
--   - generalization: C^*(q, u, n, k) the family given by (the proof of) Lemma 6.7, fixed for Section 6.3 → any family C^* = (𝒞 i)_i suitable for fault tolerance with parameters (q, u, n, k, d_i = (n/8)^i) (IsSuitableFT 𝒞 (dPar n)); reason: the family of Lemma 6.7 is suitable, so this specializes to the source; Lean cannot name the construction inside a proof, and Section 6.1 introduces Definition 6.5 as the criteria sufficient for the protocol
--   - reading: µ(u, n, d_1), the filling constant of Proposition 3.3 with its absolute exponent η → µ(u, n, d_1) = (u n (n/d_1)^u)^η with d_1 = n/8 real, for every η > 0 with HasFillingBound η; reason: Proposition 3.3 only asserts that some absolute η exists; quantifying over every admissible η specializes to it (as in missions III and IV)
--   - encoding: D ∈ D'(q, u, n, k, λ_run) → D = dPrime I Cj λ with blocks Cj : [b̄] × [k]^{[u]∖I} → PCode, InBPrime 𝒞 I Cj and λ_min ≤ λ ≤ λ_max; reason: every member of D' has this form (Definition 6.15); blocks carry their own gauge register Fin g
--   - encoding: D_b ∈ D(q, u, n, k, λ_run) ∪ {∅} → flags pres b, sets K_b ⊆ [k]^u and choices λ_b ∈ {λ_min, λ_max} (useMax b); D = famCode (restrictCode C₀) pres (kOfBlocks pres Kb) λ; reason: every such D has this form (Definitions 6.4, 6.9); absent blocks contribute nothing to the disjoint union
--   - reading: Q_{D→D'}, Q_{D'→D} do not depend on λ_run → ∃ Q₁ Q₂ after the data of D and D' (including λ_b-choices and λ') and before ∀ λ_run ∈ [0, λ̄_run]; reason: the thresholds λ_min depend on λ_run; the choice between λ_min and λ_max is part of D
--   - encoding: |N'| ≤ O(n)^u → ∃ C > 0 (after η, before all other quantifiers) with |N'| ≤ (Cn)^u; reason: constant uniform in all parameters except the absolute exponent η
--   - encoding: a quantum circuit Q using space |N'| and time T → existential finite qudit type N', postselection coordinates M, time T : ℕ and Q : Circuit F N' I O M T; space is Fintype.card N'; reason: Lean convention for 'there is a circuit' (as in missions I-IV)
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 6.19, pp. 76-80

import Mathlib
import Definitions.hex_a0.hex_f9.Def_AdvFTQC_LargeAlphabet_WorkingCodes

open scoped BigOperators Matrix ENNReal

namespace AdvFTQC.LargeAlphabet

/-- **Lemma 6.19** (switching between `D` and `D'`; arXiv:2608.16857v2, p. 76). Let `η > 0` be an
exponent for which Proposition 3.3 holds. There is a constant `C` (depending only on `η`) such that
the following holds. Let `u, n, k, q` as in Theorem 6.1 (`u ≥ 4`, `n ≥ 8`, `k ≤ n/8`, `q = q₀^{∏_i n'_i}` with `q₀ ≥ n`
a prime power, `n'_i ≥ n`), `C^*` a family suitable for fault tolerance with parameters
`(q, u, n, k, d_i = (n/8)^i)`, and `(C, Enc_C) ∈ C^{[u]}` the code fixed in Definition 6.9, so that
`C(q, u, n, k, K) = C|_K`. Let `D = D_1 ⊔ D_2 ⊔ D_3` with `D_b ∈ D(q, u, n, k, λ_run) ∪ {∅}`
(Definition 6.4): `D_b = ∅` for an absent block, and otherwise
`D_b = (C(q, u, n, k, K_b), Enc, 2^{[n]^u}|_{≥λ_b})` with `λ_b ∈ {λ_min, λ_max}`; let
`K(D) = K(D_1) ⊔ K(D_2) ⊔ K(D_3) ⊆ [3] × [k]^u ⊆ [b̄] × [k]^u`. Let `D' ∈ D'(q, u, n, k, λ_run)`
(Definition 6.15). Then there are quantum circuits `Q_{D→D'}`, `Q_{D'→D}`, which do not depend on
`λ_run`, using space `≤ (Cn)^u`, time `≤ C u⁴ n² (⌈log₂ k⌉ + 1)²` and gate set
`{X*, Z*, CX*, CCX*, Init*, CF*}`, such that for every `λ_run ∈ [0, λ̄_run]`:
1. `(Q_{D→D'}, 2^{N'_{D→D'}}|^{⊔T_{D→D'}}_{≥λ_run}, D, D')` is a mending fault-tolerant gadget for
   the channel `Ō_{D→D'}(ρ) = ρ ⊗ (|0⟩⟨0|)^{⊗ [b̄]×[k]^u ∖ K(D)}`;
2. `(Q_{D'→D}, 2^{N'_{D'→D}}|^{⊔T_{D'→D}}_{≥λ_run}, D', D)` is a mending fault-tolerant gadget for
   the channel `Ō_{D'→D}(ρ) = tr_{[b̄]×[k]^u ∖ K(D)}(ρ)`.
(The paper's time bound `O(u⁴ n² log² k)` is written with `⌈log₂ k⌉ + 1`, the `s` of the proof of
Lemma 6.11, in place of `log k`, which vanishes at `k = 1`.) -/
theorem lemma_6_19 : ∀ (η : ℝ), 0 < η → HasFillingBound η → ∃ C : ℝ, 0 < C ∧
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F]
      (u n k : ℕ) (hu : 4 ≤ u), 8 ≤ n → 8 * k ≤ n →
    ∀ (q₀ : ℕ), IsPrimePow q₀ → n ≤ q₀ →
    ∀ (n' : Fin u → ℕ), (∀ i, n ≤ n' i) → Fintype.card F = q₀ ^ ∏ i, n' i →
    ∀ (𝒞 : Fin u → Set (EncodedCode F (Fin n) (Fin k) Empty)), IsSuitableFT 𝒞 (dPar n) →
    ∀ (g₀ : ℕ) (C₀ : EncodedCode F (Fin u → Fin n) (Fin u → Fin k) (Fin g₀)), InFam 𝒞 id C₀ →
    ∀ (pres : Fin 3 → Bool) (Kb : Fin 3 → Finset (Fin u → Fin k)) (useMax : Fin 3 → Bool)
      (I : Finset (Fin u)) (Cj : JIdx u k I → PCode F ↥I n k), InBPrime 𝒞 I Cj →
    ∀ lamP : ℝ,
      ∃ (N₁ : Type) (_ : Fintype N₁) (_ : DecidableEq N₁) (M₁ : Type) (T₁ : ℕ)
        (Q₁ : Circuit F N₁ (Σ _ : {b // pres b = true}, Fin u → Fin n)
          (Σ _ : JIdx u k I, ↥I → Fin n) M₁ T₁)
        (N₂ : Type) (_ : Fintype N₂) (_ : DecidableEq N₂) (M₂ : Type) (T₂ : ℕ)
        (Q₂ : Circuit F N₂ (Σ _ : JIdx u k I, ↥I → Fin n)
          (Σ _ : {b // pres b = true}, Fin u → Fin n) M₂ T₂),
        Q₁.UsesGateSet IsGateNoH ∧ Q₂.UsesGateSet IsGateNoH ∧
        (Fintype.card N₁ : ℝ) ≤ (C * n) ^ u ∧ (Fintype.card N₂ : ℝ) ≤ (C * n) ^ u ∧
        (T₁ : ℝ) ≤ C * (u : ℝ) ^ 4 * (n : ℝ) ^ 2 * ((Nat.clog 2 k : ℝ) + 1) ^ 2 ∧
        (T₂ : ℝ) ≤ C * (u : ℝ) ^ 4 * (n : ℝ) ^ 2 * ((Nat.clog 2 k : ℝ) + 1) ^ 2 ∧
        ∀ lamRun : ℝ, 0 ≤ lamRun → lamRun ≤ lamBarRun η u n →
          lamMin η u n lamRun ≤ lamP → lamP ≤ lamMax u n →
          IsMending Q₁ (badPow (atLeast (allSubsets N₁) lamRun) T₁)
            (famCode (restrictCode C₀) pres (kOfBlocks pres Kb)
              (fun b => if useMax b then lamMax u n else lamMin η u n lamRun))
            (dPrime I Cj lamP) {padSup ((Function.Embedding.subtype _).trans (emb3 k hu))} ∧
          IsMending Q₂ (badPow (atLeast (allSubsets N₂) lamRun) T₂) (dPrime I Cj lamP)
            (famCode (restrictCode C₀) pres (kOfBlocks pres Kb)
              (fun b => if useMax b then lamMax u n else lamMin η u n lamRun))
            {ptraceSup ((Function.Embedding.subtype _).trans (emb3 k hu))} := by sorry

end AdvFTQC.LargeAlphabet
