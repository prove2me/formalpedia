-- Prove2me | Theorems.hex_1c.hex_4f.Thm_AdvFaultPCP_claim_5_9
-- name    : AdvFaultPCP.claim_5_9
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-08T10:47:57.07567+00:00
-- url     : https://prove2.me/theorems/1c4f0904-e9cb-55be-a3db-698223d0b60f
-- title:
--   Claim 5.9: the alphabet-reduced circuit of (58) is a fault-tolerant gadget for R̄ with Theorem 5.1 Item 2's thresholds (corrected: per-timestep E_run)
-- statement:
--   Let $\mathbb F_q\supseteq\mathbb F_r$, $q=r^\kappa$, $\phi$ as in Claim 5.7, and $\bar{\mathcal R}_q(\cdot)$ the function of $\bar{\mathcal R}$ with every gate replaced by its $q$-ary version, so that $\bar{\mathcal R}_q\circ\iota^{\sqcup K_{in}}=\iota^{\sqcup K_{out}}\circ\bar{\mathcal R}_r$ (Lemma 5.2). Suppose (58) $(\tilde{\mathcal R},(2^{\tilde N}|_{\ge\tilde\lambda_{run}})^{\sqcup\tilde T},\tilde D_{in},\tilde D_{out})$ is a fault-tolerant gadget for $\bar{\mathcal R}_q(\cdot)$. Let $\mathcal R$ be the $r$-ary circuit on $[\kappa]\times\tilde N$ replacing every gate of $\tilde{\mathcal R}$ by a circuit of Lemma 5.3, with the $r$-ary codes $(\phi^{-1})^{\sqcup[n]^u}\circ\mathrm{Enc}_q\circ\iota^{\sqcup K}$. If $\lambda_{run}\ge0$, $\tilde\lambda_{run}=3\kappa^3\lambda_{run}$ and (60) $\lambda_{in}\le\tilde\lambda_{in}$, $\kappa\tilde\lambda_{out}\le\lambda_{out}$ hold, then (59) $(\mathcal R,(2^N|_{\ge\lambda_{run}})^{\sqcup T},D_{in},D_{out})$ is a fault-tolerant gadget for $\bar{\mathcal R}(\cdot)=\bar{\mathcal R}_r(\cdot)$.
--
--   Differences from the source:
--   - reading: claim inside a proof, about the objects constructed there → stated for all objects with the properties the proof has established before the claim (as hypotheses); reason: a claim inside a proof is about those objects; this contains the paper's claim for them
--   - reading: D_in, D_out, λ_run, λ_in, λ_out as in Item 2 of Theorem 5.1 and λ̃ as in (57) → any thresholds with λ̃_run = 3κ³λ_run and the inequalities (60); reason: (60) is all the proof uses (p. 65)
--   - correction: E_run = 2^N|≥λ_run in (59) → (2^N|≥λ_run)^{⊔T} (per timestep); reason: notation, as in Claim 5.7
--   - encoding: codeword dits of the r-ary codes → [n]^u × [κ]; reason: the paper's (ϕ^{-1})^{⊔[n]^u}
--   - encoding: circuit R = (R_1, ..., R_T) with layer maps F_q^{N_{t-1}} -> F_q^{N_t} and faults F_t : F_q^{N_t} -> F_q^{N_t} → Circuit with active sets act t and layer maps on full states, always masked to the active set; faults likewise; supports as pairs (dit, timestep); reason: every map between the active-dit spaces arises and only the induced map is used; no instance changes
--   - encoding: codeword dits of D_in, D_out labelled by the input and output dits N_in, N_out → label maps ein, eout, required (IOLabels) to be bijections onto act 0 and act T; reason: the labelling is the identification the paper fixes; no instance changes
-- source:
--   A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, Classical Adversarial Fault-Tolerance and PCPs, arXiv:2608.16860v1, Claim 5.9 (proof of Theorem 5.1), p. 65

import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes
import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_7a.hex_2a.Def_AdvFaultPCP_Gadgets
import Definitions.hex_13.hex_45.Def_AdvFaultPCP_AlphabetSim

set_option autoImplicit false

namespace AdvFaultPCP

/-- Claim 5.9 (proof of Theorem 5.1, Item 2; arXiv:2608.16860v1, pp. 65-66), stated over the
objects of the proof. `F_q ⊇ F_r`, `q = r^κ`, `ϕ` as in Claim 5.7. `R̄_q(·)` is the function of
`R̄` with every gate replaced by its `q`-ary version, so that `R̄_q ∘ ι^{⊔K_in} = ι^{⊔K_out} ∘ R̄_r`
(Lemma 5.2). The `q`-ary gadget (58) `(R̃, (2^{Ñ}|_{≥λ̃_run})^{⊔T̃}, D̃_in, D̃_out)`,
`D̃_α = (C_α, Enc_α, 2^{[n]^u}|_{≥λ̃_α})`, is fault-tolerant for `R̄_q(·)`. `R` is the `r`-ary
circuit on `[κ] × Ñ` replacing every gate of `R̃` by a circuit of Lemma 5.3, and the `r`-ary codes
are `(ϕ^{-1})^{⊔[n]^u} ∘ Enc_α ∘ ι^{⊔K_α}`. If `λ_run ≥ 0`, `λ̃_run = 3κ³λ_run` and (60)
`λ_in ≤ λ̃_in`, `κ λ̃_out ≤ λ_out` hold, then (59) `(R, (2^N|_{≥λ_run})^{⊔T}, D_in, D_out)` is a
fault-tolerant gadget for `R̄(·) = R̄_r(·)`. -/
theorem claim_5_9 {Fr Fq : Type} [Field Fr] [Fintype Fr] [Field Fq] [Fintype Fq] [Algebra Fr Fq]
    (κ : ℕ) (hκ : 1 ≤ κ) (hq : Fintype.card Fq = Fintype.card Fr ^ κ)
    (ϕ : (Fin κ → Fr) ≃ₗ[Fr] Fq) (hϕ : ∀ a : Fr, ϕ (Pi.single ⟨0, hκ⟩ a) = algebraMap Fr Fq a)
    {ι Kin Kout Nt : Type} [Fintype ι] [Fintype Kin] [Fintype Kout] [Fintype Nt] [DecidableEq Nt]
    (Cin Cout : Submodule Fq (ι → Fq)) (EncIn : (Kin → Fq) ≃ₗ[Fq] Cin)
    (EncOut : (Kout → Fq) ≃ₗ[Fq] Cout) (RbarR : (Kin → Fr) → (Kout → Fr))
    (RbarQ : (Kin → Fq) → (Kout → Fq))
    (hRbar : ∀ x, RbarQ (fun j => algebraMap Fr Fq (x j)) = fun j => algebraMap Fr Fq (RbarR x j))
    (Rt : Circuit Fq Nt) (ein eout : ι → Nt)
    (lamRun lamIn lamOut lamRunT lamInT lamOutT : ℝ) (hrun : 0 ≤ lamRun)
    (hRunT : lamRunT = 3 * (κ : ℝ) ^ 3 * lamRun) (hIn : lamIn ≤ lamInT)
    (hOut : (κ : ℝ) * lamOutT ≤ lamOut)
    (h58 : IsFTGadget Rt ein eout (perStep (atLeast lamRunT) Rt.T)
        (DCode.ofLinear EncIn lamInT) (DCode.ofLinear EncOut lamOutT) {RbarQ})
    (R : Circuit Fr (Fin κ × Nt)) (hsim : IsLiftSimulation ϕ Rt R) :
    IsFTGadget R (fun p : ι × Fin κ => (p.2, ein p.1)) (fun p : ι × Fin κ => (p.2, eout p.1))
      (perStep (atLeast lamRun) R.T) (liftDCode ϕ EncIn lamIn) (liftDCode ϕ EncOut lamOut)
      {RbarR} := by sorry

end AdvFaultPCP
