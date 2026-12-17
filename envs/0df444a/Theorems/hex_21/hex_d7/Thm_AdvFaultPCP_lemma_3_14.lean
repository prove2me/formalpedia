-- Prove2me | Theorems.hex_21.hex_d7.Thm_AdvFaultPCP_lemma_3_14
-- name    : AdvFaultPCP.lemma_3_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:45:17.060479+00:00
-- url     : https://prove2.me/theorems/21d74964-e49a-5d35-956d-1781b1d1bd91
-- title:
--   Lemma 3.14: transversal Init, Term, X^a, CX^a and CCX^a gadgets (corrected: Init^{⊔k}, Term^{⊔k})
-- statement:
--   Let $C$ be an $[n,k]_q$ code with encoding map $\mathrm{Enc}$, $D_\alpha=(C,\mathrm{Enc},2^{[n]}|_{\ge\lambda_\alpha})$, $\lambda_{in},\lambda_{run}\ge0$. (1) With $\lambda_{out}=\lambda_{run}$ there is a fault-tolerant gadget $(\mathcal R_{Init},2^{[n]}|_{\ge\lambda_{run}},\emptyset,D_{out})$ for $\mathrm{Init}^{\sqcup k}$ using space $[n]$, time 1, gate set $\{\mathrm{Init}\}$. (2) There is a fault-tolerant gadget $(\mathcal R_{Term},\mathcal E_{run}=\emptyset,D_{in},\emptyset)$ for $\mathrm{Term}^{\sqcup k}$ using space $[n]$, time 1, gate set $\{\mathrm{Term}\}$. (3) With $\lambda_{out}=\lambda_{in}+\lambda_{run}$, for every $a\in\mathbb F_q^k$ there is a fault-tolerant gadget $(\mathcal R_{X^a},2^{[n]}|_{\ge\lambda_{run}},D_{in},D_{out})$ for $X^a=\bigsqcup_iX^{a_i}$, space $[n]$, time 1, gate set $\{X^*\}$. (4) With $\lambda_{out}=2\lambda_{in}+\lambda_{run}$, for every $a\in\mathbb F_q$ there is a fault-tolerant gadget $(\mathcal R_{CX^a},2^{[n]^{\sqcup2}}|_{\ge\lambda_{run}},D_{in}^{\sqcup2},D_{out}^{\sqcup2})$ for $(CX^a)^{\sqcup k}$, space $[n]^{\sqcup2}$, time 1, gate set $\{CX^a\}$. (5) With $\lambda_{out}=3\lambda_{in}+\lambda_{run}$: if $C'\supseteq C*C$ is an $[n,k'\ge k]_q$ code with encoding map $\mathrm{Enc}'$ such that for all $x_1,x_2$ there is $x'\in\mathbb F_q^{k'-k}$ with $\mathrm{Enc}(x_1)*\mathrm{Enc}(x_2)=\mathrm{Enc}'(x_1*x_2,x')$, and $D'_\alpha=(C',\mathrm{Enc}',2^{[n]}|_{\ge\lambda_\alpha})$, then for every $a\in\mathbb F_q$ there is a fault-tolerant gadget $(\mathcal R_{CCX^a},2^{[n]^{\sqcup3}}|_{\ge\lambda_{run}},D_{in}\sqcup D_{in}\sqcup D'_{in},D_{out}\sqcup D_{out}\sqcup D'_{out})$ for the set of functions $(x_1,x_2,x_3)\mapsto(x_1,x_2,x_3+(ax_1*x_2,x'))$, $x'\in\mathbb F_q^{k'-k}$, using space $[n]^{\sqcup3}$, time 1, gate set $\{CCX^a\}$.
--
--   Differences from the source:
--   - correction: Items 1-2: Init^{⊔k_in}, Term^{⊔k_in} → Init^{⊔k}, Term^{⊔k}; reason: k_in is not defined in the lemma; the code is [n,k]_q and the gadgets act on its k message dits
--   - reading: Item 5: Ō(x₁,x₂,x₃) = (x₁, x₂, x₃ + a x₁x₂ + x′) with x₃ ∈ F_q^{k′} → x₃ + (a·(x₁ * x₂), x′), the second part on the k′−k extra message dits; reason: the proof (p. 35) adds (0^k, 0^k, 0^k, a x′); the set over all x′ is the same
--   - encoding: the trivial decorated code ∅, [n]^{⊔2}, [n]^{⊔3}, messages F_q^{k′} of C′ → DCode.trivial (no codeword dits, message type Unit, no bad sets), Fin n ⊕ Fin n, (Fin n ⊕ Fin n) ⊕ Fin n, messages on Fin k ⊕ κ′ with |κ′| = k′ − k; reason: Lean conventions; no instance changes
--   - encoding: circuit R = (R_1, ..., R_T) with layer maps F_q^{N_{t-1}} -> F_q^{N_t} and faults F_t : F_q^{N_t} -> F_q^{N_t} → Circuit with active sets act t and layer maps on full states, always masked to the active set; faults likewise; supports as pairs (dit, timestep); reason: every map between the active-dit spaces arises and only the induced map is used; no instance changes
--   - reading: R uses gate set G (each layer a direct product of gates of G) → UsesGateSet allows identity gates in addition to G; reason: p. 16: every dit is acted on in every timestep, idling dits by identity gates; the paper's circuits for {Init, Term, CX^*} (e.g. R_A, Definition 2.12) idle dits
-- source:
--   A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, Classical Adversarial Fault-Tolerance and PCPs, arXiv:2608.16860v1, Lemma 3.14, p. 34

import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes
import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_7a.hex_2a.Def_AdvFaultPCP_Gadgets

set_option autoImplicit false

namespace AdvFaultPCP

/-- Lemma 3.14 (transversal gate gadgets; arXiv:2608.16860v1, pp. 34-35). Let `C` be an
`[n, k]_q` code with encoding map `Enc`, `D_α = (C, Enc, 2^{[n]}|_{≥λ_α})`, `λ_in, λ_run ≥ 0`.
1. With `λ_out = λ_run`: a fault-tolerant gadget `(R_Init, 2^{[n]}|_{≥λ_run}, ∅, D_out)` for
   `Init^{⊔k}`, space `[n]`, time 1, gate set `{Init}`.
2. A fault-tolerant gadget `(R_Term, ℰ_run = ∅, D_in, ∅)` for `Term^{⊔k}`, space `[n]`, time 1,
   gate set `{Term}`.
3. With `λ_out = λ_in + λ_run`, for every `a ∈ F_q^k`: a fault-tolerant gadget
   `(R_{X^a}, 2^{[n]}|_{≥λ_run}, D_in, D_out)` for `X^a = ⊔_i X^{a_i}`, space `[n]`, time 1, gate
   set `{X^*}`.
4. With `λ_out = 2λ_in + λ_run`, for every `a ∈ F_q`: a fault-tolerant gadget
   `(R_{CX^a}, 2^{[n]^{⊔2}}|_{≥λ_run}, D_in^{⊔2}, D_out^{⊔2})` for `(CX^a)^{⊔k}`, space `[n]^{⊔2}`,
   time 1, gate set `{CX^a}`.
5. With `λ_out = 3λ_in + λ_run`: for an `[n, k' ≥ k]_q` code `C' ⊇ C * C` with encoding map `Enc'`
   such that for all `x₁, x₂ ∈ F_q^k` some `x' ∈ F_q^{k'-k}` has
   `Enc(x₁) * Enc(x₂) = Enc'(x₁ * x₂, x')` (Equation (18)), and `D'_α = (C', Enc', 2^{[n]}|_{≥λ_α})`,
   for every `a ∈ F_q` a fault-tolerant gadget
   `(R_{CCX^a}, 2^{[n]^{⊔3}}|_{≥λ_run}, D_in ⊔ D_in ⊔ D'_in, D_out ⊔ D_out ⊔ D'_out)` for the set of
   functions `(x₁, x₂, x₃) ↦ (x₁, x₂, x₃ + (a x₁ * x₂, x'))`, `x' ∈ F_q^{k'-k}`, space `[n]^{⊔3}`,
   time 1, gate set `{CCX^a}`.
The message dits of `C'` are `[k] ⊔ κ'` with `|κ'| = k' - k`. -/
theorem lemma_3_14 {F : Type} [Field F] [Fintype F] (n k : ℕ) (C : Submodule F (Fin n → F))
    (Enc : (Fin k → F) ≃ₗ[F] C) (lamIn lamRun : ℝ) (hin : 0 ≤ lamIn) (hrun : 0 ≤ lamRun) :
    (∃ R : Circuit F (Fin n), UsesGateSet R {Gate.init} ∧ R.T = 1 ∧
      IsFTGadget R (fun e : Empty => e.elim) (fun i => i) (perStep (atLeast lamRun) R.T)
        DCode.trivial (DCode.ofLinear Enc lamRun) {fun _ => 0}) ∧
    (∃ R : Circuit F (Fin n), UsesGateSet R {Gate.term} ∧ R.T = 1 ∧
      IsFTGadget R (fun i => i) (fun e : Empty => e.elim) ∅
        (DCode.ofLinear Enc lamIn) DCode.trivial {fun _ => ()}) ∧
    (∀ a : Fin k → F, ∃ R : Circuit F (Fin n), UsesGateSet R (Set.range Gate.X) ∧ R.T = 1 ∧
      IsFTGadget R (fun i => i) (fun i => i) (perStep (atLeast lamRun) R.T)
        (DCode.ofLinear Enc lamIn) (DCode.ofLinear Enc (lamIn + lamRun)) {fun x => x + a}) ∧
    (∀ a : F, ∃ R : Circuit F (Fin n ⊕ Fin n), UsesGateSet R {Gate.CX a} ∧ R.T = 1 ∧
      IsFTGadget R (fun i => i) (fun i => i) (perStep (atLeast lamRun) R.T)
        ((DCode.ofLinear Enc lamIn).sum (DCode.ofLinear Enc lamIn))
        ((DCode.ofLinear Enc (2 * lamIn + lamRun)).sum (DCode.ofLinear Enc (2 * lamIn + lamRun)))
        {fun x => (x.1, a • x.1 + x.2)}) ∧
    (∀ (κ' : Type) [Fintype κ'] (C' : Submodule F (Fin n → F)) (Enc' : (Fin k ⊕ κ' → F) ≃ₗ[F] C'),
      schurSpan C C ≤ C' →
      (∀ x1 x2 : Fin k → F, ∃ x' : κ' → F,
        (Enc x1 : Fin n → F) * (Enc x2 : Fin n → F) = (Enc' (Sum.elim (x1 * x2) x') : Fin n → F)) →
      ∀ a : F, ∃ R : Circuit F ((Fin n ⊕ Fin n) ⊕ Fin n), UsesGateSet R {Gate.CCX a} ∧ R.T = 1 ∧
        IsFTGadget R (fun i => i) (fun i => i) (perStep (atLeast lamRun) R.T)
          (((DCode.ofLinear Enc lamIn).sum (DCode.ofLinear Enc lamIn)).sum
            (DCode.ofLinear Enc' lamIn))
          (((DCode.ofLinear Enc (3 * lamIn + lamRun)).sum
              (DCode.ofLinear Enc (3 * lamIn + lamRun))).sum
            (DCode.ofLinear Enc' (3 * lamIn + lamRun)))
          {o | ∃ x' : κ' → F, o = fun x => ((x.1.1, x.1.2),
            x.2 + Sum.elim (a • (x.1.1 * x.1.2)) x')}) := by sorry

end AdvFaultPCP
