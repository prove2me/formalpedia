-- Prove2me | Theorems.hex_06.hex_21.Thm_AdvFTQC_Main_claim_7_21
-- name    : AdvFTQC.Main.claim_7_21
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T09:02:49.615083+00:00
-- url     : https://prove2.me/theorems/0621b15e-8094-5526-943b-c5ad946ec453
-- title:
--   Claim 7.21 — in the proof of Lemma 7.19, after window $t$ the run of $\tilde{\mathcal Q}$ equals $(\phi^{-1})^{\sqcup N'}\circ\mathcal Q'_{\le t}[\mathcal F',\tilde\zeta]$ on a deviated input
-- statement:
--   **Setting** (proof of Lemma 7.19, pp. 110-113), as in Claim 7.20. In particular:
--   * $\tilde{\mathcal Q}$ is built from circuits as given by Lemma 7.4;
--   * $\tilde\sigma$ is an $\tilde{\mathcal E}_{\rm in}\sqcup[\ell]$-deviation of $\widetilde{\mathrm{Enc}}_{\rm in}\otimes I_\ell(\tilde\rho)$, with $\tilde\lambda_{\rm in}=\lambda'_{\rm in}-\lambda'_{\rm run}$;
--   * $\tilde{\mathcal F}$ is an $\tilde{\mathcal E}_{\rm run}$-avoiding Pauli fault and $\tilde\zeta$ a postselection;
--   * $\tilde{\mathcal F}''=(\tilde F''_0,\dots,\tilde F''_{\tilde T})$ is a Pauli fault with $\mathrm{supp}(\tilde{\mathcal F}'')\subseteq\mathrm{supp}(\tilde{\mathcal F}')$.
--
--   **Claim.** For every $t\in[T']$ there are an $\mathcal E'_{\rm in}\sqcup[\ell]$-deviation $\sigma'$ of $(\mathrm{Enc}'_{\rm in}\circ\phi^{\sqcup k'_{\rm in}})\otimes I_\ell(\tilde\rho)$ and an $\mathcal E'_{\rm run}$-avoiding Pauli fault $\mathcal F'$ for $\mathcal Q'_{\le t}$ such that
--   $$\tilde{\mathcal Q}_{\le Tt}[\tilde{\mathcal F}'',\tilde\zeta]\otimes I_\ell(\tilde\sigma)=((\phi^{-1})^{\sqcup N'}\circ\mathcal Q'_{\le t}[\mathcal F',\tilde\zeta])\otimes I_\ell(\sigma').\qquad(97)$$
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
--   - reading: equality (97) between a state of Ñ = N × N' and a state of [κ] × N' → the left side equals the right side with the ancilla qudits (N ∖ [κ]) × N' in |0⟩⟨0| (embedZero along the data qudits); reason: the ancillas were just initialized by Init_Z at step Tt and supp(F̃'') avoids them (Equation (95))
--   - encoding: σ' an E'_in ⊔ [ℓ]-deviation of (Enc'_in ∘ ϕ^{⊔k'_in}) ⊗ I_ℓ(ρ̃), mixing q'-dimensional code qudits and the r-dimensional external system → σ' written over F_r through ϕ: a blockBad(V'_in, κ, λ'_in) ⊔ [ℓ]-deviation of ϕ^{-1}((Enc'_in ∘ ϕ^{⊔k'_in}) ⊗ I_ℓ(ρ̃)); reason: a Pauli over F_r on the blocks avoids blockBad exactly when its ϕ-conjugate over F_{q'} has weight < λ'_in
--   - reading: Enc' ∘ ϕ^{⊔k_in} → Enc'_in ∘ ϕ^{⊔k'_in}; reason: the input code of Q'; k_in is k'_in (base case, p. 114)
--   - encoding: an E'_run-avoiding Pauli fault F' for Q'_{≤t} → F' : Fin T' → superoperators, Pauli and 2^{N'}|^{⊔T'}_{≥λ'_run}-avoiding; only its first t steps enter the run; reason: a fault for the first t steps extends by identities
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Claim 7.21 (proof of Lemma 7.19), p. 114

import Mathlib
import Definitions.hex_10.hex_bf.Def_AdvFTQC_Main_Simulation

open scoped BigOperators Matrix

namespace AdvFTQC.Main

/-- **Claim 7.21** (in the proof of Lemma 7.19; arXiv:2608.16857v2, p. 114).

**Setting** (proof of Lemma 7.19, pp. 110-113). `F = F_r`, `F' = F_{q'}`, `q' = r^κ`,
`ϕ = ϕ_{r,q'} : F_r^κ ≅ F_{q'}`. `D'_α = (C'_α, Enc'_α, 2^{[n'_α]}|_{≥λ'_α})` are decorated CSS
non-subsystem codes over `F_{q'}`, `λ'_α ≥ 0`, and `(Q', 2^{N'}|^{⊔T'}_{≥λ'_run}, D'_in, D'_out)` is a
fault-tolerant gadget for `Ō'` using gate set `G`, `λ'_run ≥ 0`, with layers of gates `layers`.
`Q̄_G` are circuits of Lemma 7.4 (gate set `{H*, X*, Z*, CX*, CCX*, Init*}`, time `≤ T − 2`, inputs
and outputs `[κ]` on each of their `b̄` blocks, Equation (52)), and `Q̃` is the circuit built from them
(`simCircuit`), with `T = 32 log₂ κ + 256`, `Ẽ_in = 2^{[n'_in] × [κ]}|_{≥λ̃_in}`,
`λ̃_in = λ'_in − λ'_run`, `Ẽ_run = 2^{Ñ}|^{⊔T̃}_{≥λ̃_run}`, `λ̃_run = λ'_run/(6(32 log₂ κ + 256))`.
Let `ℓ ∈ ℕ`, `ρ̃` an operator on `([k'_in] × [κ]) ⊔ [ℓ]`, `σ̃` an `Ẽ_in ⊔ [ℓ]`-deviation of
`Ẽnc_in ⊗ I_ℓ(ρ̃)`, `F̃` an `Ẽ_run`-avoiding Pauli fault for `Q̃`, `ζ̃` a postselection, and
`F̃'' = (F̃''_0, …, F̃''_{T̃})` a Pauli fault with `supp(F̃'') ⊆ supp(F̃')`.

**Claim.** For every `t ∈ [T']` there are an `E'_in ⊔ [ℓ]`-deviation `σ'` of
`(Enc'_in ∘ ϕ^{⊔k'_in}) ⊗ I_ℓ(ρ̃)` and an `E'_run`-avoiding Pauli fault `F'` for `Q'_{≤t}` such that
`Q̃_{≤Tt}[F̃'', ζ̃] ⊗ I_ℓ(σ̃) = ((ϕ^{-1})^{⊔N'} ∘ Q'_{≤t}[F', ζ̃]) ⊗ I_ℓ(σ')` (97), where the ancilla qudits
`(N ∖ [κ]) × N'` of the left side are in the state `|0⟩⟨0|` (they were just initialized). `σ'` is written
over `F_r` through `ϕ`. -/
theorem claim_7_21 {F F' : Type} [Field F] [Fintype F] [DecidableEq F] [Field F'] [Fintype F']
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
    ∀ t : ℕ, 1 ≤ t → t ≤ T' →
      ∃ (σ' : AdvFTQC.Gadgets.Op F ((V'in × Fin κ) ⊕ Fin ℓ)) (F'f : Fin T' → AdvFTQC.Gadgets.SupOp F' N' N'),
        AdvFTQC.ErrorCorrection.IsDev (AdvFTQC.ErrorCorrection.extBad (blockBad V'in κ lam'in) (Fin ℓ))
          {phiTensor (phiLabelsProd K'in φ) (phiLabelsProd V'in φ) (encLin D'in.toEncodedCode)
            (Fin ℓ) ρt} σ' ∧
        IsPauliFault F'f ∧ IsAvoidingFault (AdvFTQC.ErrorCorrection.badPow (AdvFTQC.ErrorCorrection.atLeast (AdvFTQC.ErrorCorrection.allSubsets N') lam'run) T') F'f ∧
        (S.simCircuit φ Q'.inE Q'.outE layers).partialRunPre Ft0 Ftt ζt (Fin ℓ) (simT κ * t) σt =
          embedZero ((dataEmb κ N').sumMap (Function.Embedding.refl (Fin ℓ)))
            (phiPartialRun Q' F'f ζt φ (Fin ℓ) t σ') := by sorry

end AdvFTQC.Main
