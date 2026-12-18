-- Prove2me | Theorems.hex_3e.hex_08.Thm_AdvFaultPCP_claim_5_5
-- name    : AdvFaultPCP.claim_5_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:45:31.747479+00:00
-- url     : https://prove2.me/theorems/3e08bdeb-f980-58ee-a133-0545dcaaedc3
-- title:
--   Claim 5.5: the x^r − x check turns gadget (47) into a mending subfield fault-detecting gadget for the identity on F_r^{K_in}
-- statement:
--   Let $\mathbb F_r\subseteq\mathbb F_q$, $C\subseteq\mathbb F_q^{[n]^u}$ a linear code with encoding map $\mathrm{Enc}$ on $K_{in}$ and distance $\ge D$, $\tilde\lambda_{run}\ge0$, $\tilde\lambda_{in}=D/4$, $\tilde\lambda_{det}\le D/2$. Let $\tilde{\mathcal R}^1$ be a circuit such that (47) $(\tilde{\mathcal R}^1,(2^{\tilde N^1}|_{\ge\tilde\lambda_{run}})^{\sqcup\tilde T^1},\tilde D_{in},(\tilde D'_{in})^{\sqcup2},\bigsqcup_t2^{\tilde E^1_{det,t}}|_{\ge\tilde\lambda_{det}})$ is a mending fault-detecting gadget for $\bar{\mathcal R}^1(x)=(x,(x_j^r-x_j)_j)$, with $\tilde D_{in}=(C,\mathrm{Enc},2^{[n]^u}|_{\ge\tilde\lambda_{in}})$, $\tilde D'_{in}=(C,\mathrm{Enc},2^{[n]^u}|_{\ge\tilde\lambda_{in}-2\tilde\lambda_{run}})$. Let $(\tilde{\mathcal R}^1)'$ run $\tilde{\mathcal R}^1$, then one timestep of identity gates and one timestep of Term gates on the second output block, with $\tilde E^1_{det,\tilde T^1+1}$ the second output block and $\tilde E^1_{det,\tilde T^1+2}=\emptyset$. Then (48) $((\tilde{\mathcal R}^1)',(2^{\tilde N^1}|_{\ge\tilde\lambda_{run}})^{\sqcup\tilde T^1+2},\tilde D_{in},\tilde D_{in},\bigsqcup_{\tilde t}2^{\tilde E^1_{det,\tilde t}}|_{\ge\tilde\lambda_{det}})$ is a mending fault-detecting gadget in the sense of Definition 5.4 for the identity $I_r$ on $\mathbb F_r^{K_{in}}$.
--
--   Differences from the source:
--   - reading: claim inside a proof, about the objects constructed there → stated for all objects with the properties the proof has established before the claim (as hypotheses); reason: a claim inside a proof is about those objects; this contains the paper's claim for them
--   - reading: C = C(q,u,n,k,K_in) with distance ≥ (n−8k+1)^u, λ̃_in = (n−8k+1)^u/4 and λ̃_det = (u−1)²n⁴λ̃_run ≤ (n−8k+1)^u/2 (pp. 57-58) → any linear code of distance ≥ D, λ̃_in = D/4, λ̃_det ≤ D/2; reason: the only properties of these objects the proof uses
--   - encoding: circuit R = (R_1, ..., R_T) with layer maps F_q^{N_{t-1}} -> F_q^{N_t} and faults F_t : F_q^{N_t} -> F_q^{N_t} → Circuit with active sets act t and layer maps on full states, always masked to the active set; faults likewise; supports as pairs (dit, timestep); reason: every map between the active-dit spaces arises and only the induced map is used; no instance changes
--   - encoding: codeword dits of D_in, D_out labelled by the input and output dits N_in, N_out → label maps ein, eout, required (IOLabels) to be bijections onto act 0 and act T; reason: the labelling is the identification the paper fixes; no instance changes
--   - reading: Definition 2.18 Item 1: for every x and every E in E_det, R(Enc_in x) in Enc_out(O(x)) and E is disjoint from supp tran → for every x, R(Enc_in x) in Enc_out(O(x)); and for every E in E_det, E disjoint from supp tran; reason: with E_det empty the printed quantifier order would drop the correctness requirement, contradicting Fact 2.19 (fault-tolerant = fault-detecting with E_det empty)
-- source:
--   A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, Classical Adversarial Fault-Tolerance and PCPs, arXiv:2608.16860v1, Claim 5.5 (proof of Theorem 5.1), p. 58

import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes
import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_7a.hex_2a.Def_AdvFaultPCP_Gadgets

set_option autoImplicit false

namespace AdvFaultPCP

/-- Claim 5.5 (proof of Theorem 5.1, Item 1; arXiv:2608.16860v1, p. 58), stated over the objects
of the proof. `F_r ⊆ F_q` (`r = |F_r|`), `C = C(q, u, n, k, K_in)` a linear code with encoding map
`Enc : F_q^{K_in} ≃ C` and distance `≥ D = (n - 8k + 1)^u`, `λ̃_run ≥ 0`, `λ̃_in = D/4`,
`λ̃_det ≤ D/2`. `R̃¹` (on dits `Ñ¹`, input labels `ein`, two output blocks labelled by `eout`) is
any circuit such that (47)
`(R̃¹, (2^{Ñ¹}|_{≥λ̃_run})^{⊔T̃¹}, D̃_in, (D̃'_in)^{⊔2}, ⊔_t 2^{Ẽ¹_{det,t}}|_{≥λ̃_det})` is a
mending fault-detecting gadget for `R̄¹(x) = (x, (x_j^r - x_j)_j)`, where
`D̃_in = (C, Enc, 2^{[n]^u}|_{≥λ̃_in})`, `D̃'_in = (C, Enc, 2^{[n]^u}|_{≥λ̃_in - 2λ̃_run})`.
`(R̃¹)'` runs `R̃¹`, then a timestep of identity gates, then a timestep of `Term` gates on the
second output block; `Ẽ¹_{det,T̃¹+1}` is the second output block and `Ẽ¹_{det,T̃¹+2} = ∅`.
Then (48) `((R̃¹)', (2^{Ñ¹}|_{≥λ̃_run})^{⊔T̃¹+2}, D̃_in, D̃_in, ⊔_t 2^{Ẽ¹_{det,t}}|_{≥λ̃_det})` is a
mending fault-detecting gadget in the sense of Definition 5.4 (messages in `F_r^{K_in}`) for the
identity `I_r` on `F_r^{K_in}`. -/
theorem claim_5_5 {Fr Fq : Type} [Field Fr] [Fintype Fr] [Field Fq] [Fintype Fq] [Algebra Fr Fq]
    {ι Kin N1 : Type} [Fintype ι] [Fintype Kin] [Fintype N1] [DecidableEq N1]
    (C : Submodule Fq (ι → Fq)) (Enc : (Kin → Fq) ≃ₗ[Fq] C) (D : ℝ) (hC : DistAtLeast C D)
    (lamRun lamIn lamDet : ℝ) (hrun : 0 ≤ lamRun) (hin : lamIn = D / 4) (hdet : lamDet ≤ D / 2)
    (R1 : Circuit Fq N1) (ein : ι → N1) (eout : Fin 2 × ι → N1) (E1 : ℕ → Finset N1)
    (h47 : IsFDGadget R1 ein eout (perStep (atLeast lamRun) R1.T) (DCode.ofLinear Enc lamIn)
        (DCode.pow (Fin 2) (DCode.ofLinear Enc (lamIn - 2 * lamRun))) (detFamily R1.T E1 lamDet)
        {fun x b => if b = 0 then x else fun j => x j ^ Fintype.card Fr - x j} ∧
      IsMending R1 ein eout (perStep (atLeast lamRun) R1.T)
        (DCode.pow (Fin 2) (DCode.ofLinear Enc (lamIn - 2 * lamRun))) (detFamily R1.T E1 lamDet)
        {fun x b => if b = 0 then x else fun j => x j ^ Fintype.card Fr - x j}) :
    let R1' : Circuit Fq N1 :=
      { T := R1.T + 2
        act := fun t => if t ≤ R1.T + 1 then R1.act (min t R1.T)
          else Finset.univ.image (fun i => eout (0, i))
        layer := fun t s => if t < R1.T then R1.layer t s else s }
    let E1' : ℕ → Finset N1 := fun t =>
      if t ≤ R1.T then E1 t else if t = R1.T + 1 then Finset.univ.image (fun i => eout (1, i))
      else ∅
    IsFDGadget R1' ein (fun i => eout (0, i)) (perStep (atLeast lamRun) R1'.T)
        (DCode.ofSub (Fr := Fr) Enc lamIn) (DCode.ofSub (Fr := Fr) Enc lamIn)
        (detFamily R1'.T E1' lamDet) {fun x => x} ∧
      IsMending R1' ein (fun i => eout (0, i)) (perStep (atLeast lamRun) R1'.T)
        (DCode.ofSub (Fr := Fr) Enc lamIn) (detFamily R1'.T E1' lamDet) {fun x => x} := by sorry

end AdvFaultPCP
