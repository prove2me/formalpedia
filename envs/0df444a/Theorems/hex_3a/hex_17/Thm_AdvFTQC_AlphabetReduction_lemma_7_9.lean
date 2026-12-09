-- Prove2me | Theorems.hex_3a.hex_17.Thm_AdvFTQC_AlphabetReduction_lemma_7_9
-- name    : AdvFTQC.AlphabetReduction.lemma_7_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T09:04:21.993091+00:00
-- url     : https://prove2.me/theorems/3a172572-0a04-5e56-9319-d7974d81ab4a
-- title:
--   Lemma 7.9 — the simulation circuits of Definition 7.6 are mending or smoothly-mending fault-tolerant gadgets (corrected: Definition 7.8's $2^S$, Eq. (55))
-- statement:
--   Define $q$, $q'=q^\kappa$, $D_{\rm in},D_{\rm out}\in\mathcal D(q,u,n,k,\lambda_{\rm run})$, $K$, $T$ and $\mathcal Q_{G,D_{\rm in},D_{\rm out},T}$ as in Definition 7.6, and assume $\lambda_{\min}(u,n,\lambda_{\rm run})+T\lambda_{\rm run}\le\lambda_{\max}(u,n)$ (58). Then:
--   1. Let $G\in\{H_*,X_*,Z_*,CX_*,CCX_*,\mathrm{Init}_*\}$ act on $\bar b\in[3]$ qudits. Then $(\mathcal Q_{G,D_{\rm in},D_{\rm out},T},2^{N'}|^{\sqcup T}_{\ge\lambda_{\rm run}},D_{\rm in}^{\sqcup\bar b},D_{\rm out}^{\sqcup\bar b})$ is a mending fault-tolerant gadget for $\bar{\mathcal O}_G=(\phi^{-1})^{\sqcup\bar b}\circ G\circ\phi^{\sqcup\bar b}$. It uses space $|N'|\le O(n)^u$ and time $T\le O(u^5n^2\log^3n)$.
--   2. Let $G\in CF_{Z,*}$ act on $\bar b\in\mathbb N$ qudits. Then $(\mathcal Q_{G,D_{\rm in},D_{\rm out},T},\lambda_{\rm run},D_{\rm in}^{\sqcup\bar b},D_{\rm out}^{\sqcup\bar b})$ is a smoothly-mending fault-tolerant gadget for $\bar{\mathcal O}_G[*]=(\phi^{-1})^{\sqcup\bar b}\circ G[*]\circ\phi^{\sqcup\bar b}$ (Definition 7.8). It uses space $N'=(N_0\sqcup N_1')^{\sqcup\bar b}$, $|N'|\le\bar b\cdot O(n)^u$, and time $T\le O(u^5n^2\log^3n)$.
--
--   **Lean form.** Let $\eta>0$ be an exponent for which Proposition 3.3 holds. There is $C>0$, depending only on $\eta$, such that the following holds for all parameters of Theorem 6.1:
--   * $u\ge4$, $n\ge8$, $k=\lfloor n/8\rfloor$, and $q=q_0^{\prod_in'_i}$ with $q_0\ge n$ a prime power and $n'_i\ge n$;
--   * $\kappa\le(k^u)^{1/3}/4$ and $q'=q^\kappa$;
--   * a family $\mathcal C^*$ suitable for fault tolerance, $C_0\in\mathcal C^{[u]}$, $K\subseteq[k]^u$ with $|K|=\kappa$, and $\phi$.
--
--   The statement has two parts.
--   * **(A)** The ingredients of Definition 7.6 exist within a common time $T_0\le Cu^5n^2\log^3n$.
--     * For every gate $G$ there are gadgets $\mathcal Q_1$ (for $\bar{\mathcal O}_G$) and $\mathcal Q_2$ (for $I$) as given by Item 2 of Theorem 6.1. They act on common qudits $N'$, $|N'|\le(Cn)^u$, and $T_1+T_2\le T_0$.
--     * There are such gadgets $\mathcal Q_1$ (for $\mathrm{Init}_Z^{\otimes K}$) and $\mathcal Q_2$ (for $I_K$) on $N_1'=N_1\sqcup A_1$, $|N_1'|\le(Cn)^u$, with $T_1+T_2+3\le T_0$.
--   * **(B)** Let $T$ and $\lambda_{\rm run}\in[0,\bar\lambda_{\rm run}]$ satisfy (58).
--     * Item 1 holds for the circuit of Definition 7.6, Item 1, built from any such $\mathcal Q_1$, $\mathcal Q_2$ with $T_1+T_2\le T$.
--     * Item 2 holds for the circuit of Definition 7.6, Item 2, built from any such $\mathcal Q_1$, $\mathcal Q_2$ with $T_1+T_2+3\le T$, any $\mathrm{Enc}_0$ and any $x_{\min}$ satisfying (54)-(55).
--
--   Differences from the source:
--   - reading: µ(u, n, d_1) and λ̄_run, η_min, λ_min of Theorem 6.1 with the absolute exponent η of Proposition 3.3 → every η > 0 with HasFillingBound η, quantified first; reason: Proposition 3.3 only asserts that some absolute η exists; quantifying over every admissible η specializes to it (as in missions III-V)
--   - reading: q, u, n, k, λ_run as in Theorem 6.1 (standing assumptions of Definitions 6.4 and 7.6) → u ≥ 4, n ≥ 8, k = ⌊n/8⌋, q = q₀^{∏ n'_i} with q₀ ≥ n a prime power and n'_i ≥ n, λ_run ∈ [0, λ̄_run]; reason: Definition 7.6 uses D(q, u, n, k, λ_run) of Definition 6.4, which is defined for the parameters of Theorem 6.1
--   - generalization: C(q, u, n, k, K) the codes of Theorem 6.1 (Definition 6.9 applied to the family of Lemma 6.7) → C₀|_K (restrictCode C₀ K) for any family 𝒞 suitable for fault tolerance with parameters (q, u, n, ⌊n/8⌋, d_i = (n/8)^i) and any C₀ ∈ C^{[u]}; reason: the family of Lemma 6.7 is suitable, so this specializes to the source; mission V states Section 6.3 the same way, and Lean cannot name the construction inside a proof
--   - encoding: a fixed isomorphism K ≅ [κ] composed with ϕ_{q,q'} : F_q^κ ≅ F_{q'} → φ : (↥K → F) ≃ₗ[F] F', universally quantified; reason: the composite is an arbitrary F_q-linear isomorphism F_q^K ≅ F_{q'}; the statement holds for every choice
--   - generalization: Q_{G,D_in,D_out,T} built from 'the' gadgets Q₁, Q₂ given by Item 2 of Theorem 6.1, and T = the maximum of T₁ + T₂ (+3) over all gates (Definition 7.6) → (A) such gadgets exist with T₁ + T₂ (+3) ≤ T₀ ≤ C u⁵ n² log³ n and space ≤ (Cn)^u; (B) the conclusions hold for the construction from every pair of gadgets with the guarantees of Theorem 6.1 (IsUniformMending, gate set G) and every T ≥ T₁ + T₂ (+3) with (58); reason: Theorem 6.1 only asserts that the gadgets exist, so Definition 7.6 is a choice; (B) covers every choice and every admissible T, in particular Definition 7.6's T = T₀, and (A) gives the space and time bounds of the lemma
--   - reading: Item 1: Q₁ is the gadget of Theorem 6.1 for the logical circuit Q̄_G of Lemma 7.4 → Q₁ is a gadget for the channel {Ō_G} = {(ϕ^{-1})^{⊔b̄} ∘ G ∘ ϕ^{⊔b̄}}; reason: Lemma 7.4 (52) says the channel of Q̄_G is Ō_G; the proof uses only this
--   - correction: Definition 7.8: E_{run,b} = 2^S for b ∉ B_run → the nonempty subsets of S (no fault inside S); reason: 2^S contains ∅, which no set avoids (Definition 3.21), so the printed family makes smooth mending vacuous; the text (p. 90, 'does not allow for any errors during the execution of the initialization and error-correction subroutines') and p. 104 mean 'no support in S'; see DISPROOF.md
--   - correction: Equation (55): for every y'₀ ∈ Enc(x) ⊆ C_Z, x_min(y₀ + y'₀) = x_min(y₀) + x'₀ → y'₀ ∈ Enc(x'₀); reason: typo: x'₀ is the quantified vector and Enc(x'₀) the coset whose shift is added (p. 89; used as Equation (65), p. 94)
--   - encoding: footnote 24: Q₁, Q₂ have inputs and outputs labelled by the same N₁ ⊆ N'₁ → N'₁ = (Fin u → Fin n) ⊕ A₁ with Q.inE = Q.outE = Sum.inl; reason: literal (the paper inserts swaps to arrange it)
--   - encoding: E ⊔ [ℓ] in Definitions 3.27 and 7.8 → extBad E (Fin ℓ): no bad sets on the external system; reason: mission I's convention, kept for every gadget statement of the series
--   - encoding: |N'| ≤ O(n)^u, T ≤ O(u⁵n² log³ n) → ∃ C > 0 after η, before all other quantifiers: |N'| ≤ (Cn)^u and T₀ ≤ C u⁵ n² (log n)³; reason: constant uniform in all parameters except the absolute exponent η
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 7.9, p. 91; Definition 7.6, pp. 88-89; Definition 7.8, pp. 90-91

import Mathlib
import Definitions.hex_b7.hex_3e.Def_AdvFTQC_AlphabetReduction_SmoothMending

open scoped BigOperators Matrix

namespace AdvFTQC.AlphabetReduction

/-- **Lemma 7.9** with **Definition 7.6** (arXiv:2608.16857v2, pp. 88-91). Let `η > 0` be an exponent
for which Proposition 3.3 holds. There is `C > 0` (depending only on `η`) such that the following
holds. Let `u ≥ 4`, `n ≥ 8`, `k = ⌊n/8⌋`, `q = q₀^{∏_i n'_i}` with `q₀ ≥ n` a prime power and
`n'_i ≥ n` (as in Theorem 6.1), `κ ∈ ℕ` with `κ ≤ (k^u)^{1/3}/4` and `q' = q^κ` (`F ⊆ F'`). Let
`C^*` be a family suitable for fault tolerance with parameters `(q, u, n, k, d_i = (n/8)^i)` and
`C₀ ∈ C^{[u]}`, so that `C(q, u, n, k, K) = C₀|_K` (Definition 6.9); let `K ⊆ [k]^u` with
`|K| = κ` and `ϕ_{q,q'} : F_q^K ≅ F_{q'}`. Let `D_in = (C(q,u,n,k,K), Enc, 2^{[n]^u}|_{≥λ_max})` and
`D_out = (C(q,u,n,k,K), Enc, 2^{[n]^u}|_{≥λ_min(u,n,λ_run)})` (Definition 7.6).

(A) *The circuits of Definition 7.6 exist, with space `O(n)^u` and a common time
`T = O(u⁵n² log³ n)`*: there is `T₀ ≤ C u⁵ n² log³ n` such that for every gate
`G ∈ {H*, X*, Z*, CX*, CCX*, Init*}` on `b̄ ∈ [3]` qudits there are gadgets `Q₁` (for
`Ō₁ = (ϕ^{-1})^{⊔b̄} ∘ G ∘ ϕ^{⊔b̄}`, the channel of `Q̄_G` by (52)) and `Q₂` (for `I`) as given by Item 2 of
Theorem 6.1, on common qudits `N'` with `|N'| ≤ (Cn)^u`, using gate set `G` and with
`T₁ + T₂ ≤ T₀`; and there are such gadgets `Q₁` (for `Init_Z^{⊗K}`) and `Q₂` (for `I_K`) from `D_in`
to `D_out` on `N'₁ = N₁ ⊔ A₁ ⊇ N₁ = [n]^u` with inputs and outputs `N₁`, `|N'₁| ≤ (Cn)^u` and
`T₁ + T₂ + 3 ≤ T₀`.

(B) For every `T` and every `λ_run ∈ [0, λ̄_run]` with `λ_min(u, n, λ_run) + T λ_run ≤ λ_max(u, n)` (58):
1. for every such gate `G` on `b̄` qudits and all gadgets `Q₁`, `Q₂` as in (A) with `T₁ + T₂ ≤ T`,
   `(Q_{G,D_in,D_out,T}, 2^{N'}|^{⊔T}_{≥λ_run}, D_in^{⊔b̄}, D_out^{⊔b̄})` is a mending fault-tolerant
   gadget for `Ō_G = (ϕ^{-1}_{q,q'})^{⊔b̄} ∘ G ∘ ϕ^{⊔b̄}_{q,q'}`, where `Q_{G,D_in,D_out,T}` is
   Definition 7.6, Item 1;
2. for every `b̄ ∈ ℕ`, every `f : F_{q'}^{b̄} → F_{q'}^{b̄}` (`G = CF_{Z,f}`), all gadgets `Q₁`, `Q₂` as in
   (A) with `T₁ + T₂ + 3 ≤ T`, every linear `Enc₀` with `Enc₀(x) ∈ Enc(x)` and every `x_min` satisfying
   (54)-(55), `(Q_{G,D_in,D_out,T}, λ_run, D_in^{⊔b̄}, D_out^{⊔b̄})` is a smoothly-mending fault-tolerant
   gadget for `Ō_G[*] = (ϕ^{-1})^{⊔b̄} ∘ G[*] ∘ ϕ^{⊔b̄}` (Definition 7.8), where `Q_{G,D_in,D_out,T}` is
   Definition 7.6, Item 2, on `N' = (N₀ ⊔ N'₁)^{⊔b̄}`. -/
theorem lemma_7_9 : ∀ (η : ℝ), 0 < η → HasFillingBound η → ∃ C : ℝ, 0 < C ∧
    ∀ {F F' : Type} [Field F] [Fintype F] [DecidableEq F] [Field F'] [Fintype F'] [DecidableEq F']
      [Algebra F F'] (u n : ℕ), 4 ≤ u → 8 ≤ n →
    ∀ (q₀ : ℕ), IsPrimePow q₀ → n ≤ q₀ →
    ∀ (n' : Fin u → ℕ), (∀ i, n ≤ n' i) → Fintype.card F = q₀ ^ ∏ i, n' i →
    ∀ (κ : ℕ), Fintype.card F' = Fintype.card F ^ κ →
      (κ : ℝ) ≤ (((n / 8 : ℕ) : ℝ) ^ u) ^ ((1 : ℝ) / 3) / 4 →
    ∀ (𝒞 : Fin u → Set (EncodedCode F (Fin n) (Fin (n / 8)) Empty)), IsSuitableFT 𝒞 (dPar n) →
    ∀ (K₀' : Type) [Fintype K₀'] [DecidableEq K₀']
      (C₀ : EncodedCode F (Fin u → Fin n) (Fin u → Fin (n / 8)) K₀'), InFam 𝒞 id C₀ →
    ∀ (K : Finset (Fin u → Fin (n / 8))), K.card = κ → ∀ (φ : (↥K → F) ≃ₗ[F] F'),
      -- (A): the gadgets of Definition 7.6 exist; space and time bounds
      (∃ T₀ : ℕ, (T₀ : ℝ) ≤ C * (u : ℝ) ^ 5 * (n : ℝ) ^ 2 * Real.log n ^ 3 ∧
        (∀ G : SimGate F', ∃ (N' : Type) (_ : Fintype N') (_ : DecidableEq N') (M₁ M₂ : Type)
          (T₁ T₂ : ℕ)
          (Q₁ : Circuit F N' (Σ _ : Fin G.arity, Fin u → Fin n) (Σ _ : Fin G.arity, Fin u → Fin n)
            M₁ T₁)
          (Q₂ : Circuit F N' (Σ _ : Fin G.arity, Fin u → Fin n) (Σ _ : Fin G.arity, Fin u → Fin n)
            M₂ T₂),
          T₁ + T₂ ≤ T₀ ∧ (Fintype.card N' : ℝ) ≤ (C * n) ^ u ∧ Q₁.outE = Q₂.inE ∧
          Q₁.UsesGateSet IsGateG ∧ Q₂.UsesGateSet IsGateG ∧
          IsUniformMending Q₁ (lamBarRun η u n) (simCodePow C₀ K G.arity (lamMax u n))
            (fun l => simCodePow C₀ K G.arity (lamMin η u n l))
            {conjOp (phiLabels (Fin G.arity) φ) (phiLabels (Fin G.arity) φ) G.sup} ∧
          IsUniformMending Q₂ (lamBarRun η u n) (simCodePow C₀ K G.arity (lamMax u n))
            (fun l => simCodePow C₀ K G.arity (lamMin η u n l)) {LinearMap.id}) ∧
        (∃ (A₁ : Type) (_ : Fintype A₁) (_ : DecidableEq A₁) (M₁ M₂ : Type) (T₁ T₂ : ℕ)
          (Q₁ : Circuit F ((Fin u → Fin n) ⊕ A₁) (Fin u → Fin n) (Fin u → Fin n) M₁ T₁)
          (Q₂ : Circuit F ((Fin u → Fin n) ⊕ A₁) (Fin u → Fin n) (Fin u → Fin n) M₂ T₂),
          T₁ + T₂ + 3 ≤ T₀ ∧ (Fintype.card ((Fin u → Fin n) ⊕ A₁) : ℝ) ≤ (C * n) ^ u ∧
          Q₁.inE = Function.Embedding.inl ∧ Q₁.outE = Function.Embedding.inl ∧
          Q₂.inE = Function.Embedding.inl ∧ Q₂.outE = Function.Embedding.inl ∧
          Q₁.UsesGateSet IsGateG ∧ Q₂.UsesGateSet IsGateG ∧
          IsUniformMending Q₁ (lamBarRun η u n) (simCode C₀ K (lamMax u n))
            (fun l => simCode C₀ K (lamMin η u n l)) {AdvFTQC.Gadgets.initZ ↥K} ∧
          IsUniformMending Q₂ (lamBarRun η u n) (simCode C₀ K (lamMax u n))
            (fun l => simCode C₀ K (lamMin η u n l)) {LinearMap.id})) ∧
      -- (B), Item 1
      (∀ (T : ℕ) (lamRun : ℝ), 0 ≤ lamRun → lamRun ≤ lamBarRun η u n →
        lamMin η u n lamRun + T * lamRun ≤ lamMax u n →
        ∀ (G : SimGate F') (N' : Type) [Fintype N'] [DecidableEq N'] (M₁ M₂ : Type) (T₁ T₂ : ℕ)
          (Q₁ : Circuit F N' (Σ _ : Fin G.arity, Fin u → Fin n) (Σ _ : Fin G.arity, Fin u → Fin n)
            M₁ T₁)
          (Q₂ : Circuit F N' (Σ _ : Fin G.arity, Fin u → Fin n) (Σ _ : Fin G.arity, Fin u → Fin n)
            M₂ T₂),
          T₁ + T₂ ≤ T → Q₁.outE = Q₂.inE → Q₁.UsesGateSet IsGateG → Q₂.UsesGateSet IsGateG →
          IsUniformMending Q₁ (lamBarRun η u n) (simCodePow C₀ K G.arity (lamMax u n))
            (fun l => simCodePow C₀ K G.arity (lamMin η u n l))
            {conjOp (phiLabels (Fin G.arity) φ) (phiLabels (Fin G.arity) φ) G.sup} →
          IsUniformMending Q₂ (lamBarRun η u n) (simCodePow C₀ K G.arity (lamMax u n))
            (fun l => simCodePow C₀ K G.arity (lamMin η u n l)) {LinearMap.id} →
          IsMending (idleSeq Q₁ Q₂ T) (badPow (atLeast (allSubsets N') lamRun) T)
            (simCodePow C₀ K G.arity (lamMax u n)) (simCodePow C₀ K G.arity (lamMin η u n lamRun))
            {conjOp (phiLabels (Fin G.arity) φ) (phiLabels (Fin G.arity) φ) G.sup}) ∧
      -- (B), Item 2
      (∀ (T : ℕ) (lamRun : ℝ), 0 ≤ lamRun → lamRun ≤ lamBarRun η u n →
        lamMin η u n lamRun + T * lamRun ≤ lamMax u n →
        ∀ (b : ℕ) (f : (Fin b → F') → (Fin b → F')) (A₁ : Type) [Fintype A₁] [DecidableEq A₁]
          (M₁ M₂ : Type) (T₁ T₂ : ℕ)
          (Q₁ : Circuit F ((Fin u → Fin n) ⊕ A₁) (Fin u → Fin n) (Fin u → Fin n) M₁ T₁)
          (Q₂ : Circuit F ((Fin u → Fin n) ⊕ A₁) (Fin u → Fin n) (Fin u → Fin n) M₂ T₂),
          T₁ + T₂ + 3 ≤ T →
          Q₁.inE = Function.Embedding.inl → Q₁.outE = Function.Embedding.inl →
          Q₂.inE = Function.Embedding.inl → Q₂.outE = Function.Embedding.inl →
          Q₁.UsesGateSet IsGateG → Q₂.UsesGateSet IsGateG →
          IsUniformMending Q₁ (lamBarRun η u n) (simCode C₀ K (lamMax u n))
            (fun l => simCode C₀ K (lamMin η u n l)) {AdvFTQC.Gadgets.initZ ↥K} →
          IsUniformMending Q₂ (lamBarRun η u n) (simCode C₀ K (lamMax u n))
            (fun l => simCode C₀ K (lamMin η u n l)) {LinearMap.id} →
        ∀ (Enc0 : (↥K → F) →ₗ[F] ((Fin u → Fin n) → F)), IsEnc0 (restrictCode C₀ K) Enc0 →
        ∀ (xmin : ((Fin u → Fin n) → F) → (↥K → F)), IsXmin (restrictCode C₀ K) xmin →
          IsSmoothlyMending η C₀ K φ b f (cfCircuit b (cfMap b Enc0 φ f xmin) Q₁ Q₂ T) T₁ T₂
            lamRun) := by sorry

end AdvFTQC.AlphabetReduction
