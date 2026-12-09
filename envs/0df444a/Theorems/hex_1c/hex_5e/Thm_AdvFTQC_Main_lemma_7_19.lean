-- Prove2me | Theorems.hex_1c.hex_5e.Thm_AdvFTQC_Main_lemma_7_19
-- name    : AdvFTQC.Main.lemma_7_19
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T09:02:02.384849+00:00
-- url     : https://prove2.me/theorems/1c5efb86-93f6-5dca-bfd5-c7d332dac2ed
-- title:
--   Lemma 7.19 — alphabet reduction from $q'=r^\kappa$ to $r$: $|\tilde N|\le16\kappa^3|N'|$, $\tilde T\le(32\log\kappa+256)T'$, $\tilde\lambda_{\rm run}=\lambda'_{\rm run}/(6(32\log\kappa+256))$
-- statement:
--   Fix a prime power $r$ and let $q'=r^\kappa$ for some $\kappa\in\mathbb N$, with $\phi=\phi_{r,q'}:\mathbb F_r^\kappa\cong\mathbb F_{q'}$ (Definition 7.3).
--
--   **Hypotheses.**
--   * For $\alpha\in\{\mathrm{in},\mathrm{out}\}$ and some $\lambda'_\alpha\ge0$, $D'_\alpha=(C'_\alpha,\mathrm{Enc}'_\alpha,\mathcal E'_\alpha=2^{[n'_\alpha]}|_{\ge\lambda'_\alpha})$ is an $[[n'_\alpha,k'_\alpha,d'_\alpha]]_{q'}$ decorated CSS non-subsystem code.
--   * For some $\lambda'_{\rm run}\ge0$, $(\mathcal Q',\mathcal E'_{\rm run}=2^{N'}|^{\sqcup T'}_{\ge\lambda'_{\rm run}},D'_{\rm in},D'_{\rm out})$ is a fault-tolerant gadget for a set $\bar{\mathcal O}'$ of superoperators on $q'$-dimensional qudits. It uses space $N'$, time $T'$ and gate set $\mathcal G=\{H^*,X^*,Z^*,CX^*,CCX^*,\mathrm{Init}_*,CF_*\}$.
--
--   **The codes.** For $\alpha\in\{\mathrm{in},\mathrm{out}\}$, the code $\tilde C_\alpha=(\phi^{-1})^{\sqcup n'_\alpha}(C'_\alpha)$ with encoding map $\widetilde{\mathrm{Enc}}_\alpha=(\phi^{-1})^{\sqcup n'_\alpha}\circ\mathrm{Enc}'_\alpha\circ\phi^{\sqcup k'_\alpha}$ is an $[[\tilde n_\alpha=\kappa n'_\alpha,\tilde k_\alpha=\kappa k'_\alpha,\tilde d_\alpha\ge d'_\alpha]]_r$ CSS non-subsystem code, and $\widetilde{\mathrm{Enc}}_\alpha$ is a CSS encoding map.
--
--   **The parameters.** Let $\tilde D_\alpha=(\tilde C_\alpha,\widetilde{\mathrm{Enc}}_\alpha,\tilde{\mathcal E}_\alpha=2^{[\kappa]\times[n'_\alpha]}|_{\ge\tilde\lambda_\alpha})$, with:
--   * $\tilde\lambda_{\rm in}=\lambda'_{\rm in}-\lambda'_{\rm run}$;
--   * $\tilde\lambda_{\rm out}=\kappa\lambda'_{\rm out}$;
--   * $\tilde\lambda_{\rm run}=\lambda'_{\rm run}/(6(32\log\kappa+256))$.
--
--   **Conclusion.** There is a fault-tolerant gadget $(\tilde{\mathcal Q},\tilde{\mathcal E}_{\rm run}=2^{\tilde N}|^{\sqcup\tilde T}_{\ge\tilde\lambda_{\rm run}},\tilde D_{\rm in},\tilde D_{\rm out})$ on $r$-dimensional qudits for $\tilde{\bar{\mathcal O}}=(\phi^{-1})^{\sqcup k'_{\rm out}}\circ\bar{\mathcal O}'\circ\phi^{\sqcup k'_{\rm in}}$. Here $\tilde{\mathcal Q}$ is a quantum circuit using:
--   * space $|\tilde N|\le16\kappa^3|N'|$;
--   * time $\tilde T\le(32\log\kappa+256)T'$;
--   * gate set $\mathcal G$.
--
--   Differences from the source:
--   - reading: C̃_α = (ϕ^{-1}_{r,q'})^{⊔n'_α}(C'_α) → C̃_Z = ϕ^{-1}(C'_Z), C̃_X = (ϕ^{-1}(C'^⊥_X))^⊥ (phiCode), encoding map (ϕ^{-1})^{⊔n'} ∘ Enc' ∘ ϕ^{⊔k'} on linear lifts; reason: the qudit map ϕ^{-1} sends coset states of C' to coset states, so it acts on C'_Z and on the stabilizer space C'^⊥_X; this is the reading under which Ẽnc_α is a CSS encoding map of C̃_α, as the lemma states (ϕ^{-1}(C'_X) is in general not (ϕ^{-1}(C'^⊥_X))^⊥)
--   - encoding: the code parameters [[ñ = κ n', k̃ = κ k', d̃ ≥ d']]_r stated while defining C̃_α → conclusions: C̃_α non-subsystem, Ẽnc_α a CSS encoding map, |V'_α × [κ]| = κ n'_α, dim C̃_α = κ k'_α, dist C'_α ≤ dist C̃_α (in ℕ∞); reason: the lemma asserts these parameters; distances in ℕ∞ (⊤ without nontrivial logical operators), mission I's convention
--   - generalization: Q̃ is a quantum circuit using space … and time … → additionally Q̃ uses gate set G; reason: the construction uses only gates of G (Lemma 7.4 circuits and CF* gates), and Theorem 7.1's proof needs it; dropping the clause gives the printed lemma
--   - encoding: log(κ) → Real.logb 2 κ; reason: Section 7 takes logarithms base 2 (proof of Corollary 7.18, p. 107)
--   - encoding: decorated CSS non-subsystem code D'_α (Γ trivial), r a prime power, q' = r^κ, ϕ_{r,q'}, qudits [κ] × [n'_α] → D'_α.Γ = {1}; F = F_r a finite field (|F| is then a prime power), [Algebra F F'], φ : (Fin κ → F) ≃ₗ[F] F' (which forces |F'| = |F|^κ = r^κ); qudits V'_α × Fin κ, logical qudits K'_α × Fin κ; reason: Definitions 3.23 ("if k' = 0, Γ is trivial") and 7.3; block index first
--   - encoding: fault-tolerant gadget (Definition 3.27), using gate set G → IsFTGadget (includes that Q' is a well-formed circuit and Enc' are CSS encoding maps) and Q'.UsesGateSet IsGateG; reason: mission I's definition
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 7.19, p. 110

import Mathlib
import Definitions.hex_31.hex_eb.Def_AdvFTQC_Main_FieldExt
import Definitions.hex_6f.hex_a9.Def_AdvFTQC_Main_FaultTolerance

open scoped BigOperators Matrix ENNReal

namespace AdvFTQC.Main

/-- **Lemma 7.19** (alphabet reduction from `q' = r^κ` to `r`; arXiv:2608.16857v2, p. 110). Fix a
prime power `r` (`F = F_r`, a finite field with `r` elements), let `q' = r^κ` for some `κ ∈ ℕ` (`F' = F_{q'} ⊇ F_r`), and let
`ϕ_{r,q'} : F_r^κ ≅ F_{q'}` be the `F_r`-linear isomorphism of Definition 7.3. For `α ∈ {in, out}`
and some `λ'_α ≥ 0` let `D'_α = (C'_α, Enc'_α, E'_α = 2^{[n'_α]}|_{≥λ'_α})` be an
`[[n'_α, k'_α, d'_α]]_{q'}` decorated CSS non-subsystem code. For some `λ'_run ≥ 0` let
`(Q', E'_run = 2^{N'}|^{⊔T'}_{≥λ'_run}, D'_in, D'_out)` be a fault-tolerant gadget for a set `Ō'` of
superoperators on `q'`-dimensional qudits, using space `N'`, time `T'` and gate set
`G = {H*, X*, Z*, CX*, CCX*, Init*, CF*}`. For `α ∈ {in, out}` let `C̃_α = (ϕ^{-1}_{r,q'})^{⊔n'_α}(C'_α)`
with encoding map `Ẽnc_α = (ϕ^{-1}_{r,q'})^{⊔n'_α} ∘ Enc'_α ∘ ϕ^{⊔k'_α}_{r,q'}`; it is an
`[[ñ_α = κ n'_α, k̃_α = κ k'_α, d̃_α ≥ d'_α]]_r` CSS non-subsystem code (with CSS encoding map `Ẽnc_α`).
Let `D̃_α = (C̃_α, Ẽnc_α, Ẽ_α = 2^{[n'_α] × [κ]}|_{≥λ̃_α})` with `λ̃_in = λ'_in − λ'_run`,
`λ̃_out = κ λ'_out`, and let `λ̃_run = λ'_run / (6(32 log₂ κ + 256))`. Then there is a fault-tolerant
gadget `(Q̃, Ẽ_run = 2^{Ñ}|^{⊔T̃}_{≥λ̃_run}, D̃_in, D̃_out)` on `r`-dimensional qudits for
`Õ = (ϕ^{-1}_{r,q'})^{⊔k'_out} ∘ Ō' ∘ ϕ^{⊔k'_in}_{r,q'}`, where `Q̃` is a quantum circuit using space
`|Ñ| ≤ 16κ³ |N'|`, time `T̃ ≤ (32 log₂ κ + 256) T'` and gate set `G`. -/
theorem lemma_7_19 {F F' : Type} [Field F] [Fintype F] [DecidableEq F] [Field F'] [Fintype F']
    [DecidableEq F'] [Algebra F F'] (κ : ℕ) (φ : (Fin κ → F) ≃ₗ[F] F')
    (V'in K'in V'out K'out : Type) [Fintype V'in] [DecidableEq V'in] [Fintype K'in]
    [DecidableEq K'in] [Fintype V'out] [DecidableEq V'out] [Fintype K'out] [DecidableEq K'out]
    (D'in : DecoratedCode F' V'in K'in Empty) (D'out : DecoratedCode F' V'out K'out Empty)
    (lam'in lam'out : ℝ) (hlam'in : 0 ≤ lam'in) (hlam'out : 0 ≤ lam'out)
    (hD'inE : D'in.E = AdvFTQC.ErrorCorrection.atLeast (AdvFTQC.ErrorCorrection.allSubsets V'in) lam'in)
    (hD'outE : D'out.E = AdvFTQC.ErrorCorrection.atLeast (AdvFTQC.ErrorCorrection.allSubsets V'out) lam'out)
    (hD'inΓ : D'in.Γ = {1}) (hD'outΓ : D'out.Γ = {1})
    (hD'in : D'in.toCSSCode.IsNonSubsystem) (hD'out : D'out.toCSSCode.IsNonSubsystem)
    (lam'run : ℝ) (hlam'run : 0 ≤ lam'run)
    (N' : Type) [Fintype N'] [DecidableEq N'] (M' : Type) (T' : ℕ)
    (Q' : Circuit F' N' V'in V'out M' T') (Ob' : Set (AdvFTQC.Gadgets.SupOp F' K'in K'out))
    (hQ'G : Q'.UsesGateSet IsGateG)
    (hQ' : IsFTGadget Q' (AdvFTQC.ErrorCorrection.badPow (AdvFTQC.ErrorCorrection.atLeast (AdvFTQC.ErrorCorrection.allSubsets N') lam'run) T') D'in D'out Ob') :
    -- the codes `C̃_in`, `C̃_out`
    ((phiCode φ D'in.toEncodedCode).toCSSCode.IsNonSubsystem ∧
      (phiCode φ D'in.toEncodedCode).IsCSSEncoding ∧
      Fintype.card (V'in × Fin κ) = κ * Fintype.card V'in ∧
      (phiCode φ D'in.toEncodedCode).toCSSCode.dim = κ * Fintype.card K'in ∧
      D'in.toCSSCode.dist ≤ (phiCode φ D'in.toEncodedCode).toCSSCode.dist) ∧
    ((phiCode φ D'out.toEncodedCode).toCSSCode.IsNonSubsystem ∧
      (phiCode φ D'out.toEncodedCode).IsCSSEncoding ∧
      Fintype.card (V'out × Fin κ) = κ * Fintype.card V'out ∧
      (phiCode φ D'out.toEncodedCode).toCSSCode.dim = κ * Fintype.card K'out ∧
      D'out.toCSSCode.dist ≤ (phiCode φ D'out.toEncodedCode).toCSSCode.dist) ∧
    -- the gadget `Q̃`
    ∃ (Nt : Type) (_ : Fintype Nt) (_ : DecidableEq Nt) (Mt : Type) (Tt : ℕ)
      (Qt : Circuit F Nt (V'in × Fin κ) (V'out × Fin κ) Mt Tt),
      Qt.UsesGateSet IsGateG ∧
      (Fintype.card Nt : ℝ) ≤ 16 * (κ : ℝ) ^ 3 * Fintype.card N' ∧
      (Tt : ℝ) ≤ (32 * Real.logb 2 κ + 256) * T' ∧
      IsFTGadget Qt
        (AdvFTQC.ErrorCorrection.badPow (AdvFTQC.ErrorCorrection.atLeast (AdvFTQC.ErrorCorrection.allSubsets Nt) (lam'run / (6 * (32 * Real.logb 2 κ + 256)))) Tt)
        ⟨phiCode φ D'in.toEncodedCode, {1}, AdvFTQC.ErrorCorrection.atLeast (AdvFTQC.ErrorCorrection.allSubsets _) (lam'in - lam'run)⟩
        ⟨phiCode φ D'out.toEncodedCode, {1}, AdvFTQC.ErrorCorrection.atLeast (AdvFTQC.ErrorCorrection.allSubsets _) (κ * lam'out)⟩
        {O | ∃ O' ∈ Ob', O = conjOp (phiLabelsProd K'in φ) (phiLabelsProd K'out φ) O'} := by sorry

end AdvFTQC.Main
