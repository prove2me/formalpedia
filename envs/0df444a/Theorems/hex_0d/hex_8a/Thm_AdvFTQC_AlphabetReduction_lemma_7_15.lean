-- Prove2me | Theorems.hex_0d.hex_8a.Thm_AdvFTQC_AlphabetReduction_lemma_7_15
-- name    : AdvFTQC.AlphabetReduction.lemma_7_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T09:03:45.137323+00:00
-- url     : https://prove2.me/theorems/0d8a46e7-8d57-5719-bb53-66f3956e5561
-- title:
--   Lemma 7.15 — simulative composition: a fault-tolerant gadget over $\mathbb F_{q'}$ gives one over $\mathbb F_q$ on concatenated codes (corrected: $n_i$ read as $n$)
-- statement:
--   Let $u,n\in\mathbb N$ and $q=q_0^{\prod_{i\in[u]}n'_i}$, with $q_0\ge n$ a prime power and each $n'_i\ge n$ an integer. Let $q'=q^\kappa$ for a positive integer $\kappa\le\lfloor n/8\rfloor^{u/3}/4$.
--
--   Define $\bar\lambda_{\rm run}$ as in Theorem 6.1 (43) and $T$, $\eta_T$ as in Definition 7.6 (57), and let $\lambda_{\rm run}\in[0,\bar\lambda_{\rm run}/\eta_T]$. For $\alpha\in\{\mathrm{in},\mathrm{out}\}$ let $D_\alpha=(C,\mathrm{Enc},2^{[n]^u}|_{\ge\lambda_\alpha})$ be the $[[n^u,\kappa,\ge(n/8)^u]]_q$ code of Definition 7.6, with $\lambda_{\rm in}=\lambda_{\max}$. For some $\lambda'_\alpha\ge0$ let $D'_\alpha=(C'_\alpha,\mathrm{Enc}'_\alpha,2^{[n'_\alpha]}|_{\ge\lambda'_\alpha})$ be an $[[n'_\alpha,k'_\alpha,d'_\alpha]]_{q'}$ decorated CSS non-subsystem code. For some $\lambda'_{\rm run}\ge0$ let $(\mathcal Q',2^{N'}|^{\sqcup T'}_{\ge\lambda'_{\rm run}},D'_{\rm in},D'_{\rm out})$ be a fault-tolerant gadget for a set $\bar{\mathcal O}'$ of superoperators over $\mathbb F_{q'}$, using space $N'$, time $T'$ and gate set $\mathcal G$.
--
--   Let $\lambda''_{\rm in}=\lambda'_{\rm in}-\lambda'_{\rm run}/3$, $\lambda''_{\rm run}=\lambda'_{\rm run}/3$ and $\lambda''_{\rm out}=\lambda'_{\rm out}$ (72). Then for every $\tilde\lambda_{\rm run}\le\lambda_{\rm run}\min\{\lambda''_{\rm in},\lambda''_{\rm run}\}/(18T)$ (73) there is a fault-tolerant gadget $(\tilde{\mathcal Q},2^{\tilde N}|^{\sqcup\tilde T}_{\ge\tilde\lambda_{\rm run}},\tilde D_{\rm in},\tilde D_{\rm out})$ on $q$-dimensional qudits for $\tilde{\bar{\mathcal O}}=(\phi^{-1})^{\sqcup k'_{\rm out}}\circ\bar{\mathcal O}'\circ\phi^{\sqcup k'_{\rm in}}$, where:
--   * $\tilde{\mathcal Q}$ uses space $|\tilde N|\le|N'|\cdot O(n)^u$ and time $\tilde T\le T'\cdot O(u^5n^2\log^3n)$;
--   * for $\alpha\in\{\mathrm{in},\mathrm{out}\}$, $\tilde D_\alpha=((C,\mathrm{Enc})\diamond(C'_\alpha,\mathrm{Enc}'_\alpha),2^{[\tilde n_\alpha]}|_{\ge\tilde\lambda_\alpha})$ (74) is an $[[\tilde n_\alpha=n^un'_\alpha,\tilde k_\alpha=\kappa k'_\alpha,\tilde d_\alpha\ge(n/8)^ud'_\alpha]]_q$ decorated CSS non-subsystem code;
--   * $\tilde\lambda_{\rm in}=\lambda_{\rm in}\lambda''_{\rm in}/6$ and $\tilde\lambda_{\rm out}=(9n^u/\lambda_{\rm run}+\eta_{\min}(u,n))\,T\,\tilde\lambda_{\rm run}+n^u\lambda''_{\rm out}$ (75).
--
--   Differences from the source:
--   - reading: µ(u, n, d_1) and λ̄_run, η_min, λ_min of Theorem 6.1 with the absolute exponent η of Proposition 3.3 → every η > 0 with HasFillingBound η, quantified first; reason: Proposition 3.3 only asserts that some absolute η exists; quantifying over every admissible η specializes to it (as in missions III-V)
--   - generalization: C(q, u, n, k, K) the codes of Theorem 6.1 (Definition 6.9 applied to the family of Lemma 6.7) → C₀|_K (restrictCode C₀ K) for any family 𝒞 suitable for fault tolerance with parameters (q, u, n, ⌊n/8⌋, d_i = (n/8)^i) and any C₀ ∈ C^{[u]}; reason: the family of Lemma 6.7 is suitable, so this specializes to the source; mission V states Section 6.3 the same way, and Lean cannot name the construction inside a proof
--   - encoding: a fixed isomorphism K ≅ [κ] composed with ϕ_{q,q'} : F_q^κ ≅ F_{q'} → φ : (↥K → F) ≃ₗ[F] F', universally quantified; reason: the composite is an arbitrary F_q-linear isomorphism F_q^K ≅ F_{q'}; the statement holds for every choice
--   - correction: q = q₀^{∏ n'_i} with q₀ ≥ max_{i∈[u]} n_i and n'_i ≥ n_i → n ≤ q₀ and n ≤ n'_i for all i; reason: n is a single integer in the lemma; n_i is a typo for n, as in Theorem 6.1 (q₀ ≥ n, n'_i ≥ n), whose codes the lemma uses through Definition 7.6
--   - reading: u, n ∈ ℕ (the codes of Definition 7.6 and Theorem 6.1) → u ≥ 4 and n ≥ 8; reason: Definition 7.6 uses Theorem 6.1, which assumes u ≥ 4, n ≥ 8 (standing assumption of the section)
--   - reading: T and η_T as in Definition 7.6 (Equation (57): T ≤ η_T 2^u n³) → ∃ η_T > 0 (after η, before all parameters) and ∃ T ≥ 1 with T ≤ η_T 2^u n³, before ∀ λ_run; reason: T is the time of the construction of Definition 7.6, a choice depending on the parameters but not on λ_run (Remark 7.7); the lemma holds for that T
--   - generalization: a fault-tolerant gadget Q̃ (the circuit of the proof uses gate set G) → additionally Q̃.UsesGateSet IsGateG; reason: the proof's Q̃ replaces each gate of Q'' by a circuit of Definition 7.6 over G, so the strengthened conclusion holds; it is what the recursion of Theorem 7.1 needs
--   - encoding: the [[ñ_α = n^u n'_α, k̃_α = κ k'_α, d̃_α ≥ (n/8)^u d'_α]]_q decorated CSS non-subsystem code D̃_α → physical qudits V'_α × [n]^u, dim = κ · |K'_α|, ofReal((n/8)^u) · dist(D'_α) ≤ dist in ℝ≥0∞, IsNonSubsystem, Γ = {1}; reason: ñ is the size of the qudit type; distances in ℕ∞ as in mission I
--   - encoding: 9n^u/λ_run in (75) at λ_run = 0 → Lean's x/0 = 0; reason: at λ_run = 0, (73) forces λ̃_run ≤ 0, so 2^{Ñ}|^{⊔T̃}_{≥λ̃_run} contains ∅ and no fault is avoiding; the fault-tolerance clause then constrains no run in either reading
--   - encoding: |Ñ| ≤ |N'| · O(n)^u, T̃ ≤ T' · O(u⁵n² log³ n) → ∃ C > 0 after η: |Ñ| ≤ |N'| (Cn)^u, T̃ ≤ T' · C u⁵ n² (log n)³; reason: constant uniform in all parameters except the absolute exponent η
--   - encoding: a quantum circuit using space |N| and time T → existential finite qudit type N, postselection coordinates M, time T : ℕ and Q : Circuit F N I O M T with IsWellFormed; space is Fintype.card N; reason: Lean convention for 'there is a circuit' (as in missions I-V)
--   - encoding: D'_α a decorated CSS non-subsystem code (k' = 0, so "Γ is trivial", Definition 3.23, p. 27) → D'_in.Γ = {1} and D'_out.Γ = {1} (DecoratedCode with gauge register Empty); reason: Definition 3.23 makes Γ trivial for non-subsystem codes; the Lean structure carries a Γ field, which is fixed to the trivial {1} (Γ = ∅ would make the hypothesis on Q' vacuous)
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 7.15, pp. 98-99

import Mathlib
import Definitions.hex_91.hex_72.Def_AdvFTQC_AlphabetReduction_SimCircuits
import Definitions.hex_4f.hex_94.Def_AdvFTQC_AlphabetReduction_Concatenation

open scoped BigOperators Matrix ENNReal

namespace AdvFTQC.AlphabetReduction

/-- **Lemma 7.15** (simulative composition; arXiv:2608.16857v2, pp. 98-99). Let `η > 0` be an
exponent for which Proposition 3.3 holds. There are `C > 0` and `η_T > 0` (depending only on `η`)
such that the following holds. Let `u ≥ 4`, `n ≥ 8` (Theorem 6.1), `q = q₀^{∏_{i∈[u]} n'_i}` with
`q₀ ≥ n` a prime power and each `n'_i ≥ n`, and `q' = q^κ` (`F ⊆ F'`) for a positive integer
`κ ≤ ⌊n/8⌋^{u/3}/4`. Let `C^*` be a family suitable for fault tolerance with parameters
`(q, u, n, ⌊n/8⌋, d_i = (n/8)^i)`, `C₀ ∈ C^{[u]}`, `K ⊆ [⌊n/8⌋]^u` with `|K| = κ` and
`ϕ_{q,q'} : F_q^K ≅ F_{q'}`, so that `(C, Enc) = C₀|_K` is the `[[n^u, κ, ≥ (n/8)^u]]_q` code of
Definition 7.6. Then there is `T ∈ ℕ` (the time of Definition 7.6) with `T ≤ η_T 2^u n³` (57) such
that for every `λ_run ∈ [0, λ̄_run/η_T]` the following holds, with `λ_in = λ_max(u, n)`.
For `α ∈ {in, out}` let `D'_α = (C'_α, Enc'_α, 2^{[n'_α]}|_{≥λ'_α})`, `λ'_α ≥ 0`, be an
`[[n'_α, k'_α, d'_α]]_{q'}` decorated CSS non-subsystem code, and for `λ'_run ≥ 0` let
`(Q', 2^{N'}|^{⊔T'}_{≥λ'_run}, D'_in, D'_out)` be a fault-tolerant gadget for a set `Ō'` of
superoperators on `q'`-dimensional qudits, using space `N'`, time `T'` and gate set `G`. Let
`λ''_in = λ'_in − λ'_run/3`, `λ''_run = λ'_run/3`, `λ''_out = λ'_out` (72). Then for every
`λ̃_run ≤ λ_run · min{λ''_in, λ''_run}/(18T)` (73) there is a fault-tolerant gadget on `q`-dimensional
qudits `(Q̃, 2^{Ñ}|^{⊔T̃}_{≥λ̃_run}, D̃_in, D̃_out)` for `Õ = (ϕ^{-1}_{q,q'})^{⊔k'_out} ∘ Ō' ∘ ϕ^{⊔k'_in}_{q,q'}`,
where `Q̃` is a quantum circuit using gate set `G`, space `|Ñ| ≤ |N'| · (Cn)^u` and time
`T̃ ≤ T' · C u⁵ n² log³ n`, and for `α ∈ {in, out}` the
`[[ñ_α = n^u n'_α, k̃_α = κ k'_α, d̃_α ≥ (n/8)^u d'_α]]_q` decorated CSS non-subsystem code is
`D̃_α = ((C, Enc) ⋄ (C'_α, Enc'_α), 2^{[ñ_α]}|_{≥λ̃_α})` (74) with
`λ̃_in = λ_in λ''_in / 6` and `λ̃_out = (9n^u/λ_run + η_min(u, n)) · T · λ̃_run + n^u λ''_out` (75).
The outer codes `D'_α` are non-subsystem, so their allowed gauge states are trivial, `Γ = {1}`
(Definition 3.23: "If k′ = 0, then Γ is trivial"). -/
theorem lemma_7_15 : ∀ (η : ℝ), 0 < η → HasFillingBound η → ∃ C : ℝ, 0 < C ∧ ∃ ηT : ℝ, 0 < ηT ∧
    ∀ {F F' : Type} [Field F] [Fintype F] [DecidableEq F] [Field F'] [Fintype F'] [DecidableEq F']
      [Algebra F F'] (u n : ℕ), 4 ≤ u → 8 ≤ n →
    ∀ (q₀ : ℕ), IsPrimePow q₀ → n ≤ q₀ →
    ∀ (n' : Fin u → ℕ), (∀ i, n ≤ n' i) → Fintype.card F = q₀ ^ ∏ i, n' i →
    ∀ (κ : ℕ), 1 ≤ κ → (κ : ℝ) ≤ ((n / 8 : ℕ) : ℝ) ^ ((u : ℝ) / 3) / 4 →
      Fintype.card F' = Fintype.card F ^ κ →
    ∀ (𝒞 : Fin u → Set (EncodedCode F (Fin n) (Fin (n / 8)) Empty)), IsSuitableFT 𝒞 (dPar n) →
    ∀ (K₀' : Type) [Fintype K₀'] [DecidableEq K₀']
      (C₀ : EncodedCode F (Fin u → Fin n) (Fin u → Fin (n / 8)) K₀'), InFam 𝒞 id C₀ →
    ∀ (K : Finset (Fin u → Fin (n / 8))), K.card = κ → ∀ (φ : (↥K → F) ≃ₗ[F] F'),
    ∃ T : ℕ, 1 ≤ T ∧ (T : ℝ) ≤ ηT * 2 ^ u * (n : ℝ) ^ 3 ∧
    ∀ (lamRun : ℝ), 0 ≤ lamRun → lamRun ≤ lamBarRun η u n / ηT →
    ∀ (V'in K'in V'out K'out : Type) [Fintype V'in] [DecidableEq V'in] [Fintype K'in]
      [DecidableEq K'in] [Fintype V'out] [DecidableEq V'out] [Fintype K'out] [DecidableEq K'out]
      (D'in : DecoratedCode F' V'in K'in Empty) (D'out : DecoratedCode F' V'out K'out Empty)
      (lam'in lam'out : ℝ), 0 ≤ lam'in → 0 ≤ lam'out →
      D'in.E = atLeast (allSubsets V'in) lam'in → D'out.E = atLeast (allSubsets V'out) lam'out →
      D'in.toCSSCode.IsNonSubsystem → D'out.toCSSCode.IsNonSubsystem →
      D'in.Γ = {1} → D'out.Γ = {1} →
    ∀ (lam'run : ℝ), 0 ≤ lam'run →
    ∀ (N' : Type) [Fintype N'] [DecidableEq N'] (M' : Type) (T' : ℕ)
      (Q' : Circuit F' N' V'in V'out M' T') (Ob' : Set (AdvFTQC.Gadgets.SupOp F' K'in K'out)),
      Q'.UsesGateSet IsGateG →
      IsFTGadget Q' (badPow (atLeast (allSubsets N') lam'run) T') D'in D'out Ob' →
    ∀ (lamTilRun : ℝ),
      lamTilRun ≤ lamRun * min (lam'in - lam'run / 3) (lam'run / 3) / (18 * T) →
    ∃ (Nt : Type) (_ : Fintype Nt) (_ : DecidableEq Nt) (Mt : Type) (Tt : ℕ)
      (Qt : Circuit F Nt (V'in × (Fin u → Fin n)) (V'out × (Fin u → Fin n)) Mt Tt),
      Qt.UsesGateSet IsGateG ∧
      (Fintype.card Nt : ℝ) ≤ Fintype.card N' * (C * n) ^ u ∧
      (Tt : ℝ) ≤ T' * (C * (u : ℝ) ^ 5 * (n : ℝ) ^ 2 * Real.log n ^ 3) ∧
      (concatCode (restrictCode C₀ K) D'in.toEncodedCode φ).toCSSCode.IsNonSubsystem ∧
      (concatCode (restrictCode C₀ K) D'out.toEncodedCode φ).toCSSCode.IsNonSubsystem ∧
      (concatCode (restrictCode C₀ K) D'in.toEncodedCode φ).toCSSCode.dim =
        κ * Fintype.card K'in ∧
      (concatCode (restrictCode C₀ K) D'out.toEncodedCode φ).toCSSCode.dim =
        κ * Fintype.card K'out ∧
      ENNReal.ofReal (dPar n u) * ((D'in.toCSSCode.dist : ℕ∞) : ℝ≥0∞) ≤
        (((concatCode (restrictCode C₀ K) D'in.toEncodedCode φ).toCSSCode.dist : ℕ∞) : ℝ≥0∞) ∧
      ENNReal.ofReal (dPar n u) * ((D'out.toCSSCode.dist : ℕ∞) : ℝ≥0∞) ≤
        (((concatCode (restrictCode C₀ K) D'out.toEncodedCode φ).toCSSCode.dist : ℕ∞) : ℝ≥0∞) ∧
      IsFTGadget Qt (badPow (atLeast (allSubsets Nt) lamTilRun) Tt)
        ⟨concatCode (restrictCode C₀ K) D'in.toEncodedCode φ, {1},
          atLeast (allSubsets _) (lamMax u n * (lam'in - lam'run / 3) / 6)⟩
        ⟨concatCode (restrictCode C₀ K) D'out.toEncodedCode φ, {1},
          atLeast (allSubsets _)
            ((9 * (n : ℝ) ^ u / lamRun + etaMin η u n) * T * lamTilRun + (n : ℝ) ^ u * lam'out)⟩
        {O | ∃ O' ∈ Ob', O = conjOp (phiLabelsProd K'in φ) (phiLabelsProd K'out φ) O'} := by sorry

end AdvFTQC.AlphabetReduction
