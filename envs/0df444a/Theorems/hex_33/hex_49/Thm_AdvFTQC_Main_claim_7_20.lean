-- Prove2me | Theorems.hex_33.hex_49.Thm_AdvFTQC_Main_claim_7_20
-- name    : AdvFTQC.Main.claim_7_20
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T09:03:05.939125+00:00
-- url     : https://prove2.me/theorems/3349eb88-1ab4-5127-a73e-e0fff4b8ca97
-- title:
--   Claim 7.20 — Pauli faults inside $\mathrm{supp}(\tilde{\mathcal F}')$ give an $\tilde{\mathcal E}_{\rm out}\sqcup[\ell]$-deviation of the encoded output (proof of Lemma 7.19)
-- statement:
--   **Setting** (proof of Lemma 7.19, pp. 110-113).
--   * $\mathbb F_r\subseteq\mathbb F_{q'}$ with $q'=r^\kappa$, and $\phi=\phi_{r,q'}$.
--   * $D'_\alpha=(C'_\alpha,\mathrm{Enc}'_\alpha,2^{[n'_\alpha]}|_{\ge\lambda'_\alpha})$ are decorated CSS non-subsystem codes over $\mathbb F_{q'}$, with $\lambda'_\alpha\ge0$.
--   * $(\mathcal Q',2^{N'}|^{\sqcup T'}_{\ge\lambda'_{\rm run}},D'_{\rm in},D'_{\rm out})$ is a fault-tolerant gadget for $\bar{\mathcal O}'$ using gate set $\mathcal G$, with $\lambda'_{\rm run}\ge0$.
--   * $\tilde{\mathcal Q}$ is the circuit of the proof, built from circuits $\bar{\mathcal Q}_G$ as given by Lemma 7.4. It uses $T=32\log\kappa+256$.
--   * $\tilde D_\alpha=(\tilde C_\alpha,\widetilde{\mathrm{Enc}}_\alpha,2^{[n'_\alpha]\times[\kappa]}|_{\ge\tilde\lambda_\alpha})$, with $\tilde\lambda_{\rm in}=\lambda'_{\rm in}-\lambda'_{\rm run}$ and $\tilde\lambda_{\rm out}=\kappa\lambda'_{\rm out}$.
--   * $\tilde{\mathcal E}_{\rm run}=2^{\tilde N}|^{\sqcup\tilde T}_{\ge\tilde\lambda_{\rm run}}$ with $\tilde\lambda_{\rm run}=\lambda'_{\rm run}/(6(32\log\kappa+256))$.
--   * $\tilde{\bar{\mathcal O}}=(\phi^{-1})^{\sqcup k'_{\rm out}}\circ\bar{\mathcal O}'\circ\phi^{\sqcup k'_{\rm in}}$.
--   * $\ell\in\mathbb N$; $\tilde\sigma$ is an $\tilde{\mathcal E}_{\rm in}\sqcup[\ell]$-deviation of $\widetilde{\mathrm{Enc}}_{\rm in}\otimes I_\ell(\tilde\rho)$.
--   * $\tilde{\mathcal F}$ is an $\tilde{\mathcal E}_{\rm run}$-avoiding Pauli fault and $\tilde\zeta$ a postselection for $\tilde{\mathcal Q}$; $\tilde{\mathcal F}'$ is the extended fault built from $\tilde{\mathcal F}$.
--
--   **Claim.** For every (non-extended) Pauli fault $\tilde{\mathcal F}''$ for $\tilde{\mathcal Q}$ with $\mathrm{supp}(\tilde{\mathcal F}'')\subseteq\mathrm{supp}(\tilde{\mathcal F}')$, the output $\tilde{\mathcal Q}[\tilde{\mathcal F}'',\tilde\zeta]\otimes I_\ell(\tilde\sigma)$ is an $\tilde{\mathcal E}_{\rm out}\sqcup[\ell]$-deviation of $(\widetilde{\mathrm{Enc}}_{\rm out}\circ\tilde{\bar{\mathcal O}})\otimes I_\ell(\tilde\rho)$.
--
--   Differences from the source:
--   - reading: the objects of the proof of Lemma 7.19 (Q̃, the circuits Q̄_G of Lemma 7.4, F̃, F̃', ζ̃, σ̃) → Q̃ = simCircuit built from the layers of Q' and arbitrary circuits Q̄_G on [b̄] × [16κ³] satisfying Lemma 7.4's conclusions (well formed, gate set without CF*, time ≤ T − 2, inputs/outputs [b̄] × [κ], Equation (52)); supp(F̃') = extSupp; reason: the claim holds for every admissible choice of the ingredients the page takes from Lemma 7.4; Lemma 7.4's circuit has ≤ 16κ³ qudits and fits in the allotted N × B
--   - reading: T = 32 log(κ) + 256 → T = ⌊32 log₂ κ⌋ + 256; reason: T must be an integer; equal to the page's value for κ a power of two (the use in Theorem 7.1); still ≥ 32 log₂ κ + 252 ≥ the Lemma 7.4 time + 2
--   - reading: B_{t,1} ⊔ ⋯ ⊔ B_{t,m_t} = N' (every qudit of a layer is in a gate) → qudits without a gate in a layer get the identity gate X^0 (idleFill); reason: the page assumes the gates of each layer partition N'
--   - reading: postselections of Q̃ and of Q' identified through ϕ and A (p. 111) → Q̃'s postselection coordinates are those of Q'; the replacing CF_{α,F} gate is postselected by ζ̃ ∘ b ∘ ϕ^{⊔B} (α = Z) or ζ̃ ∘ b ∘ (ϕ ∘ A^{-1})^{⊔B} (α = X); reason: Equation (93) and the paragraph before it
--   - generalization: supp(F̃'_{Tt}) for a CF* gate is supp(β_{t,i} F_{t,i}), F_{t,i} the product of the restrictions of F̃ to [κ] × B → the superset ∪_τ supp(F̃_τ) ∩ ([κ] × B) over the window; reason: a product of Paulis can only lose support, so more faults F̃'' satisfy supp(F̃'') ⊆ supp(F̃'); (95) and (96), all the proof uses, still hold; specializes to the page's support
--   - reading: F̃'' = (F̃''_1, …, F̃''_T̃) with the extended fault's pre-step F̃'_0 (p. 112) → a separate Pauli superoperator Ft0 on Ñ applied before the first time step, with supp(Ft0) × {0} ⊆ supp(F̃'); reason: the page's "slight departure" allows F̃'_0; Claim 7.21's base case uses it (σ' = P(σ'_0))
--   - reading: σ̃ a Ẽ_in ⊔ [ℓ]-deviation (p. 111), recalled as a Pauli deviation on p. 113 → σ̃ any Ẽ_in ⊔ [ℓ]-deviation of Ẽnc_in ⊗ I_ℓ(ρ̃); reason: the setting of p. 111; Pauli deviations are a special case and both claims are linear in σ̃
--   - encoding: decorated CSS non-subsystem code D'_α (Γ trivial), q' = r^κ, ϕ_{r,q'}, qudits [κ] × [n'_α] → D'_α.Γ = {1}; F = F_r, [Algebra F F'], φ : (Fin κ → F) ≃ₗ[F] F' (which forces |F'| = |F|^κ); qudits V'_α × Fin κ; reason: Definitions 3.23 and 7.3; block index first
--   - reading: (Ẽnc_out ⊗ Õ) ⊗ I_ℓ(ρ̃) → (Ẽnc_out ∘ Õ) ⊗ I_ℓ(ρ̃) (Definition 3.27's encoded set of the outputs of Õ); reason: the composition of Lemma 7.19's conclusion and of the claim's proof (p. 115); ⊗ is a typo
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Claim 7.20 (proof of Lemma 7.19), p. 113

import Mathlib
import Definitions.hex_10.hex_bf.Def_AdvFTQC_Main_Simulation

open scoped BigOperators Matrix

namespace AdvFTQC.Main

/-- **Claim 7.20** (in the proof of Lemma 7.19; arXiv:2608.16857v2, p. 113).

**Setting** (proof of Lemma 7.19, pp. 110-113), as in Claim 7.21. `F = F_r`, `F' = F_{q'}`, `q' = r^κ`,
`ϕ = ϕ_{r,q'} : F_r^κ ≅ F_{q'}`. `D'_α = (C'_α, Enc'_α, 2^{[n'_α]}|_{≥λ'_α})` are decorated CSS
non-subsystem codes over `F_{q'}`, `λ'_α ≥ 0`, and `(Q', 2^{N'}|^{⊔T'}_{≥λ'_run}, D'_in, D'_out)` is a
fault-tolerant gadget for `Ō'` using gate set `G`, `λ'_run ≥ 0`, with layers of gates `layers`.
`Q̄_G` are circuits of Lemma 7.4 (gate set `{H*, X*, Z*, CX*, CCX*, Init*}`, time `≤ T − 2`, inputs
and outputs `[κ]` on each of their `b̄` blocks, Equation (52)), and `Q̃` is the circuit built from them
(`simCircuit`), with `T = 32 log₂ κ + 256`. `D̃_α = (C̃_α, Ẽnc_α, 2^{[n'_α] × [κ]}|_{≥λ̃_α})` with
`C̃_α = (ϕ^{-1})^{⊔n'_α}(C'_α)`, `λ̃_in = λ'_in − λ'_run`, `λ̃_out = κ λ'_out`;
`Ẽ_run = 2^{Ñ}|^{⊔T̃}_{≥λ̃_run}`, `λ̃_run = λ'_run/(6(32 log₂ κ + 256))`;
`Õ = (ϕ^{-1})^{⊔k'_out} ∘ Ō' ∘ ϕ^{⊔k'_in}`. Let `ℓ ∈ ℕ`, `ρ̃` an operator on `([k'_in] × [κ]) ⊔ [ℓ]`,
`σ̃` an `Ẽ_in ⊔ [ℓ]`-deviation of `Ẽnc_in ⊗ I_ℓ(ρ̃)`, `F̃` an `Ẽ_run`-avoiding Pauli fault for `Q̃`
and `ζ̃` a postselection for `Q̃`; `supp(F̃')` is the support of the extended fault `F̃'` built from
`F̃` (`extSupp`).

**Claim.** For every (non-extended) Pauli fault `F̃'' = (F̃''_0, …, F̃''_{T̃})` for `Q̃` with
`supp(F̃'') ⊆ supp(F̃')`, the output `Q̃[F̃'', ζ̃] ⊗ I_ℓ(σ̃)` is an `Ẽ_out ⊔ [ℓ]`-deviation of
`(Ẽnc_out ∘ Õ) ⊗ I_ℓ(ρ̃)`. -/
theorem claim_7_20 {F F' : Type} [Field F] [Fintype F] [DecidableEq F] [Field F'] [Fintype F']
    [DecidableEq F'] [Algebra F F'] (κ : ℕ) (φ : (Fin κ → F) ≃ₗ[F] F')
    -- the codes `D'_in`, `D'_out` and the fault-tolerant gadget `Q'` over `F_{q'}`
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
    (layers : Fin T' → List (Gate F' N' M'))
    (hlayD : ∀ t, (layers t).Pairwise fun g h => Disjoint g.qudits h.qudits)
    (hlayS : ∀ t ζ, Q'.step t ζ = layerSup (layers t) ζ)
    (hlayM : ∀ x : M', ∃! p : Σ t : Fin T', Fin (layers t).length,
      x ∈ ((layers p.1).get p.2).postCoords)
    (hQ' : IsFTGadget Q' (AdvFTQC.ErrorCorrection.badPow (AdvFTQC.ErrorCorrection.atLeast (AdvFTQC.ErrorCorrection.allSubsets N') lam'run) T') D'in D'out Ob')
    -- the circuits `Q̄_G` of Lemma 7.4
    (S : SimCircs F F' κ)
    (hSwf : ∀ G, (S.Q G).IsWellFormed) (hSG : ∀ G, (S.Q G).UsesGateSet IsGateNoCF)
    (hSin : ∀ G, (S.Q G).inE = (Function.Embedding.refl _).prodMap (kEmb κ))
    (hSout : ∀ G, (S.Q G).outE = (Function.Embedding.refl _).prodMap (kEmb κ))
    (hST : ∀ G, S.T G + 2 ≤ simT κ)
    (hS52 : ∀ G ζ (ρ : AdvFTQC.Gadgets.Op F (Fin G.arity × Fin κ)),
      phiOp (phiLabelsProd (Fin G.arity) φ) ((S.Q G).postRun ζ ρ) =
        G.sup (phiOp (phiLabelsProd (Fin G.arity) φ) ρ))
    -- the input `σ̃`, an `Ẽ_in ⊔ [ℓ]`-deviation of `Ẽnc_in ⊗ I_ℓ(ρ̃)`
    (ℓ : ℕ) (ρt : AdvFTQC.Gadgets.Op F ((K'in × Fin κ) ⊕ Fin ℓ)) (σt : AdvFTQC.Gadgets.Op F ((V'in × Fin κ) ⊕ Fin ℓ))
    (hσt : AdvFTQC.ErrorCorrection.IsDev (AdvFTQC.ErrorCorrection.extBad (AdvFTQC.ErrorCorrection.atLeast (AdvFTQC.ErrorCorrection.allSubsets (V'in × Fin κ)) (lam'in - lam'run)) (Fin ℓ))
      ((⟨phiCode φ D'in.toEncodedCode, {1}, AdvFTQC.ErrorCorrection.atLeast (AdvFTQC.ErrorCorrection.allSubsets _) (lam'in - lam'run)⟩ :
        DecoratedCode F (V'in × Fin κ) (K'in × Fin κ) Empty).encSet (Fin ℓ) {ρt}) σt)
    -- the `Ẽ_run`-avoiding Pauli fault `F̃` and the postselection `ζ̃` for `Q̃`
    (Ft : Fin (simT κ * T') → AdvFTQC.Gadgets.SupOp F (N' × Fin (16 * κ ^ 3)) (N' × Fin (16 * κ ^ 3)))
    (hFtP : IsPauliFault Ft)
    (hFt : IsAvoidingFault (AdvFTQC.ErrorCorrection.badPow (AdvFTQC.ErrorCorrection.atLeast (AdvFTQC.ErrorCorrection.allSubsets (N' × Fin (16 * κ ^ 3)))
      (lam'run / (6 * (32 * Real.logb 2 κ + 256)))) (simT κ * T')) Ft)
    (ζt : M' → ℂ)
    -- a Pauli fault `F̃'' = (F̃''_0, …, F̃''_{T̃})` for `Q̃` with `supp(F̃'') ⊆ supp(F̃')`
    (Ft0 : AdvFTQC.Gadgets.SupOp F (N' × Fin (16 * κ ^ 3)) (N' × Fin (16 * κ ^ 3))) (hFt0 : AdvFTQC.Gadgets.IsPauliSup Ft0)
    (hFt0S : ∀ x ∈ AdvFTQC.Gadgets.supSupp Ft0, (x, 0) ∈ extSupp (simT κ) layers Ft)
    (Ftt : Fin (simT κ * T') → AdvFTQC.Gadgets.SupOp F (N' × Fin (16 * κ ^ 3)) (N' × Fin (16 * κ ^ 3)))
    (hFttP : IsPauliFault Ftt)
    (hFttS : ∀ p ∈ faultSupp Ftt, (p.1, p.2.val + 1) ∈ extSupp (simT κ) layers Ft) :
    AdvFTQC.ErrorCorrection.IsDev (AdvFTQC.ErrorCorrection.extBad (AdvFTQC.ErrorCorrection.atLeast (AdvFTQC.ErrorCorrection.allSubsets (V'out × Fin κ)) (κ * lam'out)) (Fin ℓ))
      ((⟨phiCode φ D'out.toEncodedCode, {1}, AdvFTQC.ErrorCorrection.atLeast (AdvFTQC.ErrorCorrection.allSubsets _) (κ * lam'out)⟩ :
        DecoratedCode F (V'out × Fin κ) (K'out × Fin κ) Empty).encSet (Fin ℓ)
        (logicalImage {O | ∃ O' ∈ Ob', O = conjOp (phiLabelsProd K'in φ) (phiLabelsProd K'out φ) O'}
          (Fin ℓ) ρt))
      ((S.simCircuit φ Q'.inE Q'.outE layers).corruptedRunPre Ft0 Ftt ζt (Fin ℓ) σt) := by sorry

end AdvFTQC.Main
