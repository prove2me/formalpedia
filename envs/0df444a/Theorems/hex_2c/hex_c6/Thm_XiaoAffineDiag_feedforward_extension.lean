-- Prove2me | Theorems.hex_2c.hex_c6.Thm_XiaoAffineDiag_feedforward_extension
-- name    : XiaoAffineDiag.feedforward_extension
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:42:19.733633+00:00
-- url     : https://prove2.me/theorems/2cc6a44c-7c4f-5162-a8f8-1573cd445ec1
-- title:
--   Feedforward extension — unitary rewrite identities (S52), (S53), (S59), (S61) and Clifford, efficiently evaluable overlaps
-- statement:
--   **Setting.** Registers $\mathbb A$ ($n_A$) and $\mathbb B$ ($n_B$); readout basis $Q$ on $\mathbb A$; checks $H_i$ and logical representatives $L_j$ on $\mathbb A$ (the rows of $H_Q$, $L_Q$). An outcome $x$ has syndrome $\mathbf s(x)=H_Qx$ and raw logical bits $l(x)=L_Qx$. There is a feedforward $R_l$ on $\mathbb B$ and a decoded logical correction $d_L(\mathbf s)$. The rewrite is $F_R=\sum_l\Pi_l\otimes R_l$ and $W=F_RU_0$, and the noisy unitary part is $U_0C_a$.
--
--   1. (S52) $(\langle x|_{\mathbb A}\otimes I_{\mathbb B})F_R=R_{l(x)}(\langle x|_{\mathbb A}\otimes I_{\mathbb B})$ for every $Q$-basis state $|x\rangle$. (S53) If the feedforward composes as $R_{l+d}=R_dR_l$, then $(\langle x|\otimes R_{l(x)+d_L(\mathbf s(x))})U_0C_a|\Omega\rangle=(\langle x|\otimes R_{d_L(\mathbf s(x))})WC_a|\Omega\rangle$.
--   2. (S59) Assume rank-one projectors $\Pi^{\mathbb A}_{\mathbf s,r}$ with $\sum_r\Pi^{\mathbb A}_{\mathbf s,r}=\sum_{x:H_Qx=\mathbf s}|x\rangle\langle x|_{\mathbb A}$ (S56), and Pauli corrections with $P^{\mathbb A}_{\mathbf s,r}\Pi^{\mathbb A}_{\mathbf s,r}=|\eta\rangle\langle\eta|P^{\mathbb A}_{\mathbf s,r}$ (S57). Let $P^{\mathbb B}$, $\Pi^{\mathbb B}$ be any operators on $\mathbb B$, and put $K_r=P^{\mathbb A}_{\mathbf s,r}\Pi^{\mathbb A}_{\mathbf s,r}\otimes P^{\mathbb B}\Pi^{\mathbb B}R_{d}$ (S58), $\rho'_a=WC_a|\Omega\rangle\langle\Omega|C_a^\dagger W^\dagger$ and $\tau^{\mathbb B}_{a,\mathbf s}=\sum_{x:H_Qx=\mathbf s}|v_{a,x}\rangle\langle v_{a,x}|$. Then $\sum_rK_r\rho'_aK_r^\dagger=|\eta\rangle\langle\eta|_{\mathbb A}\otimes P^{\mathbb B}\Pi^{\mathbb B}\tau^{\mathbb B}_{a,\mathbf s}(\Pi^{\mathbb B})^\dagger(P^{\mathbb B})^\dagger$, however entangled $\rho'_a$ is.
--   3. (S61) Assume moreover that $P^{\mathbb B}$ is a Pauli recovery $P^{\mathbb B}\Pi^{\mathbb B}_{\mathbf s_B}=\Pi^{\mathbb B}_0P^{\mathbb B}$ for commuting Hermitian checks on $\mathbb B$, that $W|\Omega\rangle=|\eta\rangle_{\mathbb A}\otimes|\phi\rangle_{\mathbb B}$ (S55), and that $\Pi^{\mathbb B}_0|\phi\rangle=|\phi\rangle$. Put $|\Phi\rangle=W|\Omega\rangle$ and $C_{\mathbf s,r,\mathbf s_B}=W^\dagger(P^{\mathbb A}_{\mathbf s,r}\otimes P^{\mathbb B}R_d)W$ (S62). Then $\sum_r|\langle\Phi|K_rWC_a|\Omega\rangle|^2=\sum_r|\langle\Phi|(P^{\mathbb A}_{\mathbf s,r}\otimes P^{\mathbb B}R_d)WC_a|\Omega\rangle|^2=\sum_r|\langle\Omega|C_{\mathbf s,r,\mathbf s_B}C_a|\Omega\rangle|^2=\langle\phi|\rho^{\mathbb B}_{\rm rec}|\phi\rangle$, with $\rho^{\mathbb B}_{\rm rec}=P^{\mathbb B}\Pi^{\mathbb B}\tau^{\mathbb B}_{a,\mathbf s}\Pi^{\mathbb B}(P^{\mathbb B})^\dagger$. Dividing by $p_a(\mathbf s,\mathbf s_B)$ gives the conditional logical fidelity $F_{a|\mathbf s,\mathbf s_B}$.
--   4. Take a layered $\mathcal{AD}^{(3)}$ circuit $U_0$ and either gadget of Fig. S3: state teleportation with Pauli feedforward, or gate teleportation of a diagonal $D$ of level $\le3$. Then for every fault configuration $a$, all Paulis $P^{\mathbb A},P^{\mathbb B}$ and all corrections $d$, both $C_a=U_0^\dagger U_{0,a}$ and $W^\dagger(P^{\mathbb A}\otimes P^{\mathbb B}R_d)W$ are Clifford. One deterministic word-RAM program computes every squared overlap $|\langle\Omega|W^\dagger(P^{\mathbb A}\otimes P^{\mathbb B}R_d)WC_a|\Omega\rangle|^2$ exactly from its encoded data, within $c\,(\text{input length}+1)^k$.
--
--   Differences from the source:
--   - reading: "the method extends to circuits with feedforward … by rewriting the original circuit through a unitary representation" (p. 3) → the identities (S52), (S53), (S59), (S61) and the Clifford property and polynomial-time evaluability of each overlap in (S61); reason: the main text refers to Section S5 for this content; the sum over the exponentially many $r$ is not claimed to be computable in polynomial time (the paper estimates it by Monte Carlo)
--   - generalization: (S52), (S53) for the gadgets' feedforward and for $U_{0,a}=U_0C_a$ → for any feedforward family $R$ (with $R_{l+d}=R_dR_l$ for (S53)) and any operators $U_0$, $C_a$; reason: the identities are algebraic; both gadgets satisfy the composition law
--   - generalization: (S59) for the syndrome projector $\Pi^{\mathbb B}_{\mathbf s_B}$, its recovery $P^{\mathbb B}_{\mathbf s_B}$ and $d=d_L(\mathbf s)$ → for any operators $P^{\mathbb B}$, $\Pi^{\mathbb B}$ (with $(\Pi^{\mathbb B})^\dagger$ on the right, which is $\Pi^{\mathbb B}$ for the paper's Hermitian projectors) and any correction $d$; reason: the proof uses only (S56), (S57) and rank one
--   - encoding: the virtual outcomes $r$; (S56); rank-one projectors → a finite index type; the completeness relation and $\Pi^{\mathbb A}_{\mathbf s,r}=|\varphi\rangle\langle\varphi|$ with $\varphi$ a unit vector as hypotheses; reason: same assumptions
--   - generalization: (S61): $F_{a|\mathbf s,\mathbf s_B}=\frac1{p_a}\sum_r\dots$ → the numerators (the sums before division by $p_a(\mathbf s,\mathbf s_B)$) are equal, for any correction $d$; reason: dividing by $p_a$ gives (S61); the sums are equal even when $p_a=0$
--   - encoding: "Clifford"; "efficiently evaluable using stabilizer-state methods" → an element of $\mathcal C^{(2)}$; a deterministic word-RAM program with output in $\mathbb Z[\zeta_8][1/2]$ within $c\,(\text{input length}+1)^k$; reason: the gadget is given by its syntax: state teleportation ($Q=X$, $R_l=Z(\sum_jl_j\bar z_j)$) or gate teleportation ($Q=Z$, $R_l=DX(\sum_jl_j\bar x_j)D^\dagger$ with $D$ a list of diagonal generators of level $\le3$)
-- source:
--   Xiao, Hangleiter, Bonilla Ataides, Mehta, Menon, Lukin, Gullans, Efficient fidelity simulation of high-rate magic distillation circuits, arXiv:2610.03605v1, p. 3; Section S5, Eqs. (S51)-(S62), SM pp. 13-15 (PDF pp. 20-22)

import Mathlib
import Definitions.hex_e2.hex_ea.Def_XiaoAffineDiag_PauliString
import Definitions.hex_25.hex_c8.Def_XiaoAffineDiag_cliffordLevel
import Definitions.hex_a9.hex_64.Def_XiaoAffineDiag_adGroup
import Definitions.hex_7e.hex_91.Def_XiaoAffineDiag_noisyMat
import Definitions.hex_b6.hex_41.Def_XiaoAffineDiag_RAM
import Definitions.hex_49.hex_61.Def_XiaoAffineDiag_encodings
import Definitions.hex_38.hex_80.Def_XiaoAffineDiag_feedforwardOp

open Matrix

namespace XiaoAffineDiag

/-- **Feedforward extension: teleportation gadgets** (arXiv:2610.03605v1, p. 3; Section S5,
Eqs. (S51)–(S62), SM pp. 13–15, PDF pp. 20–22). Registers `A` (`n_A`) and `B` (`n_B`); readout
basis `Q` on `A`; checks `H_i` and logical representatives `L_j` on `A` (rows of `H_Q`, `L_Q`);
for an outcome `x`, `s(x) = H_Q x` and `l(x) = L_Q x`; feedforward `R_l` on `B`; decoded logical
correction `d_L(s)`; `F_R = Σ_l Π_l ⊗ R_l`; `W = F_R U₀`; the noisy unitary part `U₀ C_a`.

1. (S52) `(⟨x|_A ⊗ I_B) F_R = R_{l(x)} (⟨x|_A ⊗ I_B)` for every `Q`-basis state `|x⟩`; (S53) if the
   feedforward composes as `R_{l+d} = R_d R_l`, then
   `(⟨x|_A ⊗ R_{l(x) + d_L(s(x))}) U₀ C_a|Ω⟩ = (⟨x|_A ⊗ R_{d_L(s(x))}) W C_a|Ω⟩`.
2. (S59) For rank-one projectors `Π^A_{s,r}` with `Σ_r Π^A_{s,r} = Σ_{x : H_Q x = s} |x⟩⟨x|_A` (S56),
   Pauli corrections with `P^A_{s,r} Π^A_{s,r} = |η⟩⟨η| P^A_{s,r}` (S57), and any operators `P^B`,
   `Π^B` on `B`: with `K_r = P^A_{s,r} Π^A_{s,r} ⊗ P^B Π^B R_{d_L(s)}` (S58),
   `ρ'_a = W C_a|Ω⟩⟨Ω|C_a† W†` and `τ^B_{a,s} = Σ_{x : H_Q x = s} |v_{a,x}⟩⟨v_{a,x}|`,
   `Σ_r K_r ρ'_a K_r† = |η⟩⟨η|_A ⊗ P^B Π^B τ^B_{a,s} (Π^B)† (P^B)†` (whatever the entanglement of
   `ρ'_a`; `(Π^B)† = Π^B` for the syndrome projectors of the paper).
3. (S61) If moreover `P^B` is a Pauli recovery `P^B Π^B_{s_B} = Π^B_0 P^B` for commuting Hermitian
   checks on `B`, the ideal rewritten output is `W|Ω⟩ = |η⟩_A ⊗ |ϕ⟩_B` (S55) with `Π^B_0|ϕ⟩ = |ϕ⟩`,
   then with `|Φ⟩ = W|Ω⟩` and
   `C_{s,r,s_B} = W† (P^A_{s,r} ⊗ P^B R_{d_L(s)}) W` (S62):
   `Σ_r |⟨Φ|K_r W C_a|Ω⟩|² = Σ_r |⟨Φ|(P^A_{s,r} ⊗ P^B R_{d_L(s)}) W C_a|Ω⟩|²
     = Σ_r |⟨Ω|C_{s,r,s_B} C_a|Ω⟩|² = ⟨ϕ|ρ^B_rec|ϕ⟩` with `ρ^B_rec = P^B Π^B τ^B_{a,s} Π^B (P^B)†`
   (dividing by `p_a(s, s_B)` gives the conditional logical fidelity `F_{a|s,s_B}`).
4. For a layered `AD(3)` circuit `U₀`, either gadget of Fig. S3 (state teleportation with Pauli
   feedforward, or gate teleportation of a diagonal `D` of level `≤ 3`), every fault configuration
   `a` and all Pauli `P^A`, `P^B` and corrections `d`: `C_a = U₀† U₀,a` and
   `W† (P^A ⊗ P^B R_d) W` are Clifford; and one deterministic word-RAM program computes every
   squared overlap `|⟨Ω|W† (P^A ⊗ P^B R_d) W C_a|Ω⟩|²` exactly from its encoded data within
   `c · (input length + 1)^k` steps. -/
theorem feedforward_extension :
    (∀ (nA nB k r : ℕ) (Q : ReadoutBasis) (H : Fin r → Bits nA) (L : Fin k → Bits nA)
        (R : (Fin k → ZMod 2) → Op nB) (U₀ Ca : Op (nA + nB)) (Ω : Vec (nA + nB))
        (dL : (Fin r → ZMod 2) → (Fin k → ZMod 2)),
        (∀ x : Bits nA, braA (qBasis Q x) * feedforwardOp Q L R =
          R (fun j => L j ⬝ᵥ x) * braA (qBasis Q x)) ∧
        ((∀ l d, R (l + d) = R d * R l) → ∀ x : Bits nA,
          (R ((fun j => L j ⬝ᵥ x) + dL (fun i => H i ⬝ᵥ x)) * braA (qBasis Q x)) *ᵥ
              ((U₀ * Ca) *ᵥ Ω) =
            (R (dL (fun i => H i ⬝ᵥ x)) * braA (qBasis Q x)) *ᵥ
              ((feedforwardOp Q L R * U₀ * Ca) *ᵥ Ω))) ∧
    (∀ (nA nB k r : ℕ) (Q : ReadoutBasis) (H : Fin r → Bits nA) (L : Fin k → Bits nA)
        (R : (Fin k → ZMod 2) → Op nB) (U₀ Ca : Op (nA + nB)) (Ω : Vec (nA + nB))
        (s : Fin r → ZMod 2) (d : Fin k → ZMod 2) (ι : Type) [Fintype ι]
        (projA : ι → Op nA) (pA : ι → PauliString nA) (η : Vec nA) (PB projB : Op nB),
        star η ⬝ᵥ η = 1 →
        (∀ i, ∃ φ : Vec nA, star φ ⬝ᵥ φ = 1 ∧ projA i = ketBra φ φ) →
        ∑ i, projA i = ∑ x ∈ Finset.univ.filter (fun x : Bits nA => (fun i => H i ⬝ᵥ x) = s),
          ketBra (qBasis Q x) (qBasis Q x) →
        (∀ i, pauliMat (pA i) * projA i = ketBra η η * pauliMat (pA i)) →
        ∑ i, tensorOp (pauliMat (pA i) * projA i) (PB * projB * R d) *
            ketBra ((feedforwardOp Q L R * U₀ * Ca) *ᵥ Ω) ((feedforwardOp Q L R * U₀ * Ca) *ᵥ Ω) *
            (tensorOp (pauliMat (pA i) * projA i) (PB * projB * R d))ᴴ =
          tensorOp (ketBra η η) (PB * projB *
            (∑ x ∈ Finset.univ.filter (fun x : Bits nA => (fun i => H i ⬝ᵥ x) = s),
              ketBra ((R d * braA (qBasis Q x)) *ᵥ ((feedforwardOp Q L R * U₀ * Ca) *ᵥ Ω))
                ((R d * braA (qBasis Q x)) *ᵥ ((feedforwardOp Q L R * U₀ * Ca) *ᵥ Ω))) *
            projBᴴ * PBᴴ)) ∧
    (∀ (nA nB k r rB : ℕ) (Q : ReadoutBasis) (H : Fin r → Bits nA) (L : Fin k → Bits nA)
        (R : (Fin k → ZMod 2) → Op nB) (U₀ Ca : Op (nA + nB)) (Ω : Vec (nA + nB))
        (s : Fin r → ZMod 2) (d : Fin k → ZMod 2) (ι : Type) [Fintype ι]
        (projA : ι → Op nA) (pA : ι → PauliString nA) (η : Vec nA)
        (MB : Fin rB → PauliString nB) (sB : Fin rB → ZMod 2) (pB : PauliString nB) (ϕ : Vec nB),
        star η ⬝ᵥ η = 1 →
        (∀ i, ∃ φ : Vec nA, star φ ⬝ᵥ φ = 1 ∧ projA i = ketBra φ φ) →
        ∑ i, projA i = ∑ x ∈ Finset.univ.filter (fun x : Bits nA => (fun i => H i ⬝ᵥ x) = s),
          ketBra (qBasis Q x) (qBasis Q x) →
        (∀ i, pauliMat (pA i) * projA i = ketBra η η * pauliMat (pA i)) →
        IsCommutingHermitian MB →
        pauliMat pB * syndProj MB sB = syndProj MB 0 * pauliMat pB →
        syndProj MB 0 *ᵥ ϕ = ϕ →
        (feedforwardOp Q L R * U₀) *ᵥ Ω = tensorVec η ϕ →
        (∑ i, Complex.normSq (braket ((feedforwardOp Q L R * U₀) *ᵥ Ω)
            (tensorOp (pauliMat (pA i) * projA i) (pauliMat pB * syndProj MB sB * R d) *
              (feedforwardOp Q L R * U₀) * Ca) Ω) =
          ∑ i, Complex.normSq (braket ((feedforwardOp Q L R * U₀) *ᵥ Ω)
            (tensorOp (pauliMat (pA i)) (pauliMat pB * R d) * (feedforwardOp Q L R * U₀) * Ca) Ω)) ∧
        (∑ i, Complex.normSq (braket ((feedforwardOp Q L R * U₀) *ᵥ Ω)
            (tensorOp (pauliMat (pA i)) (pauliMat pB * R d) * (feedforwardOp Q L R * U₀) * Ca) Ω) =
          ∑ i, Complex.normSq (braket Ω
            ((feedforwardOp Q L R * U₀)ᴴ * tensorOp (pauliMat (pA i)) (pauliMat pB * R d) *
              (feedforwardOp Q L R * U₀) * Ca) Ω)) ∧
        (∑ i, Complex.normSq (braket ((feedforwardOp Q L R * U₀) *ᵥ Ω)
            (tensorOp (pauliMat (pA i) * projA i) (pauliMat pB * syndProj MB sB * R d) *
              (feedforwardOp Q L R * U₀) * Ca) Ω) =
          (braket ϕ (pauliMat pB * syndProj MB sB *
            (∑ x ∈ Finset.univ.filter (fun x : Bits nA => (fun i => H i ⬝ᵥ x) = s),
              ketBra ((R d * braA (qBasis Q x)) *ᵥ ((feedforwardOp Q L R * U₀ * Ca) *ᵥ Ω))
                ((R d * braA (qBasis Q x)) *ᵥ ((feedforwardOp Q L R * U₀ * Ca) *ᵥ Ω))) *
            syndProj MB sB * (pauliMat pB)ᴴ) ϕ).re)) ∧
    (∀ (nA nB k : ℕ) (g : Gadget nA nB k) (U₀ : Circuit (nA + nB))
        (a : FaultConfig (nA + nB) U₀.length) (pA : PauliString nA) (pB : PauliString nB)
        (d : Fin k → ZMod 2),
        g.WF → U₀.IsAD 3 →
        (∃ V ∈ cliffordLevel (nA + nB) 2, (V : Op (nA + nB)) = (circuitMat U₀)ᴴ * noisyMat U₀ a) ∧
        ∃ V ∈ cliffordLevel (nA + nB) 2, (V : Op (nA + nB)) =
          (feedforwardOp g.Q g.L g.R * circuitMat U₀)ᴴ * tensorOp (pauliMat pA) (pauliMat pB * g.R d) *
            (feedforwardOp g.Q g.L g.R * circuitMat U₀)) ∧
    (∃ P : Program, IsDeterministic P ∧ ∃ c k' : ℕ,
      ∀ (nA nB k : ℕ) (g : Gadget nA nB k) (U₀ : Circuit (nA + nB))
        (a : FaultConfig (nA + nB) U₀.length) (pA : PauliString nA) (pB : PauliString nB)
        (d : Fin k → ZMod 2) (S : Fin (nA + nB) → PauliString (nA + nB)) (Ω : Vec (nA + nB)),
        g.WF → U₀.IsAD 3 → IsStabState S Ω →
        RunsWithin noOracles P
            (initConfig ([(nA : ℤ), (nB : ℤ)] ++ encGadget g ++ encCircuit U₀ ++ encPaulis S ++
              encFault a ++ encPauli pA ++ encPauli pB ++ encBits d))
            (c * (([(nA : ℤ), (nB : ℤ)] ++ encGadget g ++ encCircuit U₀ ++ encPaulis S ++
              encFault a ++ encPauli pA ++ encPauli pB ++ encBits d).length + 1) ^ k') ∧
        ∀ cfg ∈ (runSteps noOracles P
            (initConfig ([(nA : ℤ), (nB : ℤ)] ++ encGadget g ++ encCircuit U₀ ++ encPaulis S ++
              encFault a ++ encPauli pA ++ encPauli pB ++ encBits d))
            (c * (([(nA : ℤ), (nB : ℤ)] ++ encGadget g ++ encCircuit U₀ ++ encPaulis S ++
              encFault a ++ encPauli pA ++ encPauli pB ++ encBits d).length + 1) ^ k')).support,
          decValue (output cfg) = (Complex.normSq (braket Ω
            ((feedforwardOp g.Q g.L g.R * circuitMat U₀)ᴴ *
              tensorOp (pauliMat pA) (pauliMat pB * g.R d) *
              (feedforwardOp g.Q g.L g.R * circuitMat U₀) *
              ((circuitMat U₀)ᴴ * noisyMat U₀ a)) Ω) : ℂ)) := by sorry

end XiaoAffineDiag
