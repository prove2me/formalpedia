-- Prove2me | Theorems.hex_2d.hex_fd.Thm_AdvFaultPCP_lemma_3_1
-- name    : AdvFaultPCP.lemma_3_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:42:20.396788+00:00
-- url     : https://prove2.me/theorems/2dfd0fe9-4cd4-56af-ba1d-7dfe6f681a78
-- title:
--   Lemma 3.1: error-detection gadget for tensor codes (mending, λ_det = ρ/8 · λ_out)
-- statement:
--   Let $\eta>1$ satisfy Lemma 2.5 and $\rho=\rho(u,n,d)=1/(un(n/d)^u)^\eta$, $u,n,d\ge1$. For $[n,k_i,d_i\ge d]_q$ codes $C^i$ with encoding maps $\mathrm{Enc}^i$, $C=\bigotimes C^i$ with $\mathrm{Enc}=\bigotimes\mathrm{Enc}^i$, $N=[n]^u$, $K=\prod[k_i]$, $D=d^u$, and $\lambda_{in},\lambda_{run},\lambda_{out},\lambda_{det}>0$ with $\lambda_{in}\le D/2$, $\lambda_{out}\ge\frac{8u^2n^4}{\rho}\lambda_{run}$, $\lambda_{det}=\frac{\rho}{8}\lambda_{out}$, let $D_\alpha=(C,\mathrm{Enc},2^N|_{\ge\lambda_\alpha})$. There are a circuit $\mathcal R$ using gate set $\{\mathrm{Init},\mathrm{Term},CX^*\}$, space $|N'|\le(u+1)n^u$, time $T\le un^2+2$, with input and output dits $N$, and $E_{det}\subseteq N'$ such that $(\mathcal R,(2^{N'}|_{\ge\lambda_{run}})^{\sqcup T},D_{in},D_{out},2^{E_{det}\times\{T-1\}}|_{\ge\lambda_{det}})$ is a mending fault-detecting gadget for the identity $I_K$.
--
--   Differences from the source:
--   - reading: rho(u,n,d) = 1/(un (n/d)^u)^eta for the absolute constant eta > 1 of Lemma 2.5 [Vid15] → binders (eta : R) (1 < eta) (TensorTestable eta), rho eta u n d; reason: Lemma 2.5 is quoted, not proved here; the statement holds for every eta > 1 for which the quoted bound holds, which contains the paper's eta
--   - encoding: u, n, d ∈ ℕ → 1 ≤ u, 1 ≤ n, 1 ≤ d; reason: ρ(u,n,d) divides by u n (n/d)^u, undefined when u, n or d is 0
--   - encoding: [n, k, >= d]_q code (distance >= d) → linear code with a linear isomorphism Enc : F_q^K ~ C and DistAtLeast C d: every nonzero codeword has weight >= d; reason: same codes; the zero code is covered
--   - encoding: circuit R = (R_1, ..., R_T) with layer maps F_q^{N_{t-1}} -> F_q^{N_t} and faults F_t : F_q^{N_t} -> F_q^{N_t} → Circuit with active sets act t and layer maps on full states, always masked to the active set; faults likewise; supports as pairs (dit, timestep); reason: every map between the active-dit spaces arises and only the induced map is used; no instance changes
--   - encoding: codeword dits of D_in, D_out labelled by the input and output dits N_in, N_out → label maps ein, eout, required (IOLabels) to be bijections onto act 0 and act T; reason: the labelling is the identification the paper fixes; no instance changes
--   - reading: R uses gate set G (each layer a direct product of gates of G) → UsesGateSet allows identity gates in addition to G; reason: p. 16: every dit is acted on in every timestep, idling dits by identity gates; the paper's circuits for {Init, Term, CX^*} (e.g. R_A, Definition 2.12) idle dits
--   - reading: Definition 2.18 Item 1: for every x and every E in E_det, R(Enc_in x) in Enc_out(O(x)) and E is disjoint from supp tran → for every x, R(Enc_in x) in Enc_out(O(x)); and for every E in E_det, E disjoint from supp tran; reason: with E_det empty the printed quantifier order would drop the correctness requirement, contradicting Fact 2.19 (fault-tolerant = fault-detecting with E_det empty)
--   - reading: D_in and D_out both have codeword dits N → one label map e for the input and the output dits; reason: both decorated codes are on N = [n]^u, which the circuit keeps (p. 24: dits in N are only controls)
-- source:
--   A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, Classical Adversarial Fault-Tolerance and PCPs, arXiv:2608.16860v1, Lemma 3.1, p. 23

import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes
import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_7a.hex_2a.Def_AdvFaultPCP_Gadgets

set_option autoImplicit false

namespace AdvFaultPCP

/-- Lemma 3.1 (error-detection gadget for tensor codes; arXiv:2608.16860v1, p. 23). Let `η > 1`
satisfy Lemma 2.5 (`TensorTestable η`) and `ρ = ρ(u, n, d)`. For `[n, k_i, d_i ≥ d]_q` codes `C^i`
with encoding maps `Enc^i`, `C = ⊗ C^i` with `Enc = ⊗ Enc^i`, `N = [n]^u`, `K = ∏[k_i]`, `D = d^u`,
and `λ_in, λ_run, λ_out, λ_det > 0` with `λ_in ≤ D/2`, `λ_out ≥ 8u²n⁴/ρ · λ_run`,
`λ_det = ρ/8 · λ_out`, there are a circuit `R` using gate set `{Init, Term, CX^*}`, space
`|N'| ≤ (u+1)n^u` and time `T ≤ un² + 2`, with input and output dits `N`, and a set
`E_det ⊆ N'`, such that `(R, (2^{N'}|_{≥λ_run})^{⊔T}, D_in, D_out, 2^{E_det × {T-1}}|_{≥λ_det})`
is a mending fault-detecting gadget for the identity `I_K`, where
`D_α = (C, Enc, 2^N|_{≥λ_α})`. -/
theorem lemma_3_1 (η : ℝ) (hη : 1 < η) (hTT : TensorTestable η)
    {F : Type} [Field F] [Fintype F] (u n d : ℕ) (hu : 1 ≤ u) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (k : Fin u → ℕ) (C : Fin u → Submodule F (Fin n → F))
    (Enc : ∀ i, (Fin (k i) → F) ≃ₗ[F] C i) (hC : ∀ i, DistAtLeast (C i) (d : ℝ))
    (lamIn lamRun lamOut lamDet : ℝ) (hin : 0 < lamIn) (hrun : 0 < lamRun) (hout : 0 < lamOut)
    (hdet : 0 < lamDet) (h1 : lamIn ≤ (d : ℝ) ^ u / 2)
    (h2 : 8 * (u : ℝ) ^ 2 * (n : ℝ) ^ 4 / rho η u n d * lamRun ≤ lamOut)
    (h3 : lamDet = rho η u n d / 8 * lamOut) :
    ∃ (N' : Type) (_ : Fintype N') (R : Circuit F N') (e : (Fin u → Fin n) → N') (Edet : Finset N'),
      UsesGateSet R (initTermCXGates F) ∧ Fintype.card N' ≤ (u + 1) * n ^ u ∧
      R.T ≤ u * n ^ 2 + 2 ∧
      IsFDGadget R e e (perStep (atLeast lamRun) R.T)
        ⟨tensorEnc k (fun _ => n) (fun i x => (Enc i x : Fin n → F)), atLeast lamIn⟩
        ⟨tensorEnc k (fun _ => n) (fun i x => (Enc i x : Fin n → F)), atLeast lamOut⟩
        (detFamily R.T (fun t => if t = R.T - 1 then Edet else ∅) lamDet) {fun x => x} ∧
      IsMending R e e (perStep (atLeast lamRun) R.T)
        ⟨tensorEnc k (fun _ => n) (fun i x => (Enc i x : Fin n → F)), atLeast lamOut⟩
        (detFamily R.T (fun t => if t = R.T - 1 then Edet else ∅) lamDet) {fun x => x} := by sorry

end AdvFaultPCP
