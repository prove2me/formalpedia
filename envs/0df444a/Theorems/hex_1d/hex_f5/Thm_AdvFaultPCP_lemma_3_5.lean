-- Prove2me | Theorems.hex_1d.hex_f5.Thm_AdvFaultPCP_lemma_3_5
-- name    : AdvFaultPCP.lemma_3_5
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-08T10:43:46.707362+00:00
-- url     : https://prove2.me/theorems/1df5fdb2-33ce-5cb4-986f-a9fde2d1125b
-- title:
--   Lemma 3.5: direction-by-direction decoding is a fault-tolerant error-correction gadget on tensor codes (corrected: decoders per the prose of Definition 3.2, T_Dec ≥ 1)
-- statement:
--   For $u,n,d\ge1$ let $C^i$ be $[n,k_i,d_i\ge d]_q$ codes with encoding maps $\mathrm{Enc}^i$, each having a radius-$\lambda_{Dec}$ decoder $\mathcal R^i_{Dec}$ ($\lambda_{Dec}\ge1$) using space $N_{Dec}$, time $T_{Dec}\ge1$ and gate set $\mathcal G_{Dec}$. Let $C=\bigotimes C^i$ with $\mathrm{Enc}=\bigotimes\mathrm{Enc}^i$, $N=[n]^u$, $K=\prod[k_i]$. For $\lambda_{run}\ge0$ let $\lambda_{in}=(\lambda_{Dec}/2)^u$ and $\lambda_{out}=\big(\frac{2^u+1}{\lambda_{Dec}/2n}\big)^u u^2n\,T_{Dec}\lambda_{run}$, and $D_\alpha=(C,\mathrm{Enc},2^N|_{\ge\lambda_\alpha})$. There is a circuit $\mathcal R$ using space $|N'|=n^{u-1}|N_{Dec}|$, time $T=uT_{Dec}$ and gate set $\mathcal G_{Dec}$ such that $(\mathcal R,(2^{N'}|_{\ge\lambda_{run}})^{\sqcup T},D_{in},D_{out})$ is a fault-tolerant gadget for $I_K$.
--
--   Differences from the source:
--   - correction: Definition 3.2: decoder = fault-tolerant gadget (R, E_run = 2^{N'}, (C, Enc, 2^{[n]}|>=lambda), (C, Enc, 2^{[n]})) → IsRadiusDecoder: E_run = (2^{N'}|>=1)^{sqcup T} (only the zero fault avoids) and output family 2^{[n]}|>=1 (exact output); reason: as printed both families contain the empty set, so no fault (not even the zero fault) is avoiding and no output is a deviation; every circuit with R(Enc x) = Enc x would be a "decoder" and the lemma would fail for a decoder that does not correct; the prose on p. 25 ("on any y within < lambda of c it outputs c; need not output anything meaningful in the presence of a fault") fixes the repair
--   - correction: a radius-λ_Dec decoder using time T_Dec (any T_Dec ∈ ℕ) → hypothesis 1 ≤ T_Dec; reason: boundary: at T_Dec = 0 (e.g. u = n = d = 1, C¹ = F_q, λ_Dec = 1, the identity circuit is a radius-1 decoder of time 0) λ_out = 0, the output family 2^N|≥0 contains ∅ and no output is a deviation, while T = u T_Dec = 0 lets the zero fault avoid E_run, so Item 2 of Definition 2.17 fails for the input y = c; the paper's decoders (Lemma 3.3) take time Θ(n² log q) ≥ 1; excluded: decoders of time 0 (DISPROOF.md)
--   - correction: "encoding map Enc²" → encoding maps Enc^i; reason: typo; the lemma is about the codes C^i
--   - encoding: u, n, d ∈ ℕ → 1 ≤ u, 1 ≤ n, 1 ≤ d; reason: [n]^u, the columns and the decoders are those of positive parameters; n^{u−1} uses natural subtraction
--   - encoding: [n, k, >= d]_q code (distance >= d) → linear code with a linear isomorphism Enc : F_q^K ~ C and DistAtLeast C d: every nonzero codeword has weight >= d; reason: same codes; the zero code is covered
--   - encoding: circuit R = (R_1, ..., R_T) with layer maps F_q^{N_{t-1}} -> F_q^{N_t} and faults F_t : F_q^{N_t} -> F_q^{N_t} → Circuit with active sets act t and layer maps on full states, always masked to the active set; faults likewise; supports as pairs (dit, timestep); reason: every map between the active-dit spaces arises and only the induced map is used; no instance changes
--   - encoding: codeword dits of D_in, D_out labelled by the input and output dits N_in, N_out → label maps ein, eout, required (IOLabels) to be bijections onto act 0 and act T; reason: the labelling is the identification the paper fixes; no instance changes
--   - reading: D_in and D_out on the dits N → input and output label maps ein, eout may differ; reason: the lemma does not say the output sits on the input dits; the decoders may output on other dits
-- source:
--   A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, Classical Adversarial Fault-Tolerance and PCPs, arXiv:2608.16860v1, Lemma 3.5, p. 26

import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes
import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_7a.hex_2a.Def_AdvFaultPCP_Gadgets

set_option autoImplicit false

namespace AdvFaultPCP

/-- Lemma 3.5 (error-correction gadget for tensor codes; arXiv:2608.16860v1, p. 26). For
`[n, k_i, d_i ≥ d]_q` codes `C^i` with encoding maps `Enc^i`, each having a radius-`λ_Dec`
decoder `R^i_Dec` (`λ_Dec ≥ 1`, Definition 3.2) using space `N_Dec`, time `T_Dec` and gate set
`G_Dec`, the tensor code `C = ⊗ C^i` with `Enc = ⊗ Enc^i`, `N = [n]^u`, `K = ∏[k_i]`, and
`λ_run ≥ 0`, `λ_in = (λ_Dec/2)^u`, `λ_out = ((2^u + 1)/(λ_Dec/(2n)))^u · u² n · T_Dec · λ_run`,
there is a circuit `R` using space `|N'| = n^{u-1} |N_Dec|`, time `T = u T_Dec` and gate set
`G_Dec` such that `(R, (2^{N'}|_{≥λ_run})^{⊔T}, D_in, D_out)` is a fault-tolerant gadget for
`I_K`, `D_α = (C, Enc, 2^N|_{≥λ_α})`. The decoders take at least one timestep (`T_Dec ≥ 1`):
at `T_Dec = 0` the threshold `λ_out` is `0` and the statement fails (see the mission notes). -/
theorem lemma_3_5 {F : Type} [Field F] [Fintype F] (u n d : ℕ) (hu : 1 ≤ u) (hn : 1 ≤ n)
    (hd : 1 ≤ d) (k : Fin u → ℕ) (C : Fin u → Submodule F (Fin n → F))
    (Enc : ∀ i, (Fin (k i) → F) ≃ₗ[F] C i) (hC : ∀ i, DistAtLeast (C i) (d : ℝ))
    (lamDec : ℝ) (hlam : 1 ≤ lamDec) (NDec : Type) [Fintype NDec] (TDec : ℕ) (hTDec : 1 ≤ TDec)
    (GDec : Set (Gate F)) (Dec : Fin u → Circuit F NDec) (dein deout : Fin u → Fin n → NDec)
    (hDec : ∀ i, IsRadiusDecoder (fun x => (Enc i x : Fin n → F)) lamDec (Dec i) (dein i)
      (deout i) ∧ (Dec i).T = TDec ∧ UsesGateSet (Dec i) GDec)
    (lamRun : ℝ) (hrun : 0 ≤ lamRun) :
    ∃ (N' : Type) (_ : Fintype N') (R : Circuit F N') (ein eout : (Fin u → Fin n) → N'),
      Fintype.card N' = n ^ (u - 1) * Fintype.card NDec ∧ R.T = u * TDec ∧ UsesGateSet R GDec ∧
      IsFTGadget R ein eout (perStep (atLeast lamRun) R.T)
        ⟨tensorEnc k (fun _ => n) (fun i x => (Enc i x : Fin n → F)), atLeast ((lamDec / 2) ^ u)⟩
        ⟨tensorEnc k (fun _ => n) (fun i x => (Enc i x : Fin n → F)),
          atLeast (((2 ^ u + 1) / (lamDec / (2 * n))) ^ u * (u : ℝ) ^ 2 * n * TDec * lamRun)⟩
        {fun x => x} := by sorry

end AdvFaultPCP
