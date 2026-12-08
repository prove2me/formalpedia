-- Prove2me | Theorems.hex_3d.hex_ef.Thm_XiaoAffineDiag_theorem_7
-- name    : XiaoAffineDiag.theorem_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:41:53.569933+00:00
-- url     : https://prove2.me/theorems/3defd05d-3e43-5dac-b5ba-99662e1eee82
-- title:
--   Theorem 7 — Eq. (8) and an unbiased polynomial-cost estimator of $\langle O\rangle_{\rm out}$ for $O\in\mathcal{XD}^{(2)}_n$
-- statement:
--   **Complete-syndrome setting.** The checks $M_1,\dots,M_m$ generate the output reference group, so $\Pi^{\rm out}_0=\Pi_0$. The input reference generators are $G_j$ with $\Pi^{\rm in}_0=\prod_j(I+G_j)/2$, and $U\Pi^{\rm in}_0U^\dagger=\Pi^{\rm out}_0$ (Eq. (6)). The Pauli corrections satisfy $Q_{\mathbf s}\Pi_{\mathbf s}Q_{\mathbf s}^\dagger=\Pi_0$.
--
--   1. (Eq. (8)) For every operator $O$, every noise law and every layered affine–diagonal circuit, the corrected expectation $\langle O\rangle_{\rm out}=\sum_ep_e\sum_{\mathbf s}\operatorname{Tr}(OQ_{\mathbf s}\Pi_{\mathbf s}\rho_e\Pi_{\mathbf s}Q_{\mathbf s}^\dagger)$ equals $\sum_{e,\mathbf s}p_e\langle\Omega|C_e^\dagger C_{\mathbf s}^\dagger\Pi^{\rm in}_0O^{\rm in}\Pi^{\rm in}_0C_{\mathbf s}C_e|\Omega\rangle$.
--   2. Every $O\in\mathcal{XD}^{(2)}_n$ is $e^{i\phi}$ times an operator in the normal form (S41).
--   3. Fix one randomized word-RAM program. Give it $(n,C,S,G,M,o)$, where $C$ is a layered $\mathcal{AD}^{(3)}$ circuit, $S$ a tableau of the initial stabilizer state $|\Omega\rangle=\Pi^{\rm in}_0|\Omega\rangle$, and $O=e^{i\phi}o\in\mathcal{XD}^{(2)}_n$ with $o$ in normal form. Give it oracle access to the noise sampler (oracle 0) and to $\mathbf s\mapsto Q_{\mathbf s}$ (oracle 1). It halts within $c\,(n+m+|C|+T+1+\#G)^k$, and its output has finite support and expectation exactly $\langle O\rangle_{\rm out}$ once multiplied by $e^{i\phi}$.
--
--   Differences from the source:
--   - generalization: Eq. (8) for $O\in\mathcal{XD}^{(2)}_n$ and $U\in\mathcal{AD}^{(3)}_n$ → clause 1 for every operator $O$ and every layered affine–diagonal circuit of any level; reason: the derivation (S38) uses only the unitarity of $U$, Eq. (6) and the correction identity; the paper's case is a special case
--   - encoding: "efficiently" / "polynomial time" with no cost model fixed → a fixed program of the word RAM of the module `RAM` (unit-cost operations on $O(\log L)$-bit words, longer numbers charged by length), halting on every run within $c\,(n+m+|C|+T+1)^k$ with $c,k$ fixed before all instances; reason: the paper counts unit-cost operations on bits, indices and small-ring entries; one polynomial in the instance size fixed in advance is the meaning of polynomial time
--   - encoding: circuit-level Pauli noise; the corrections $Q_{\mathbf s}$ → oracle 0 returns an encoded sample of the noise law $p$; oracle 1 returns $Q_{\mathbf s}$; a call costs its query and answer lengths; reason: the noise is given by a sampler and the corrections by a decoder, neither of whose costs the theorem counts
--   - encoding: $O\in\mathcal{XD}^{(2)}_n$ given to the estimator → $O=e^{i\phi}o$ with $o$ in the normal form (S41) as input; clause 2 proves that every $O\in\mathcal{XD}^{(2)}_n$ has such a form; reason: an algorithm needs a finite description of $O$; the global phase factors out of $\langle O\rangle_{\rm out}$
--   - encoding: complete output syndrome; $U\Pi^{\rm in}_0U^\dagger=\Pi^{\rm out}_0$ → Eq. (6) with $\Pi^{\rm out}_0$ the zero-syndrome projector of the measured checks; reason: the measured checks generate the output reference group, so their zero-syndrome projector is $\Pi^{\rm out}_0$
--   - encoding: "admits an unbiased Monte Carlo estimator" → the output law has finite support and expectation (sum over outputs of probability times decoded value) exactly $\langle O\rangle_{\rm out}$; reason: finite support makes the expectation a finite sum with no junk value
-- source:
--   Xiao, Hangleiter, Bonilla Ataides, Mehta, Menon, Lukin, Gullans, Efficient fidelity simulation of high-rate magic distillation circuits, arXiv:2610.03605v1, Theorem 7, SM p. 8 (PDF p. 15), proof SM pp. 8-9; Eq. (8), p. 4

import Mathlib
import Definitions.hex_e2.hex_ea.Def_XiaoAffineDiag_PauliString
import Definitions.hex_25.hex_c8.Def_XiaoAffineDiag_cliffordLevel
import Definitions.hex_a9.hex_64.Def_XiaoAffineDiag_adGroup
import Definitions.hex_7e.hex_91.Def_XiaoAffineDiag_noisyMat
import Definitions.hex_b6.hex_41.Def_XiaoAffineDiag_RAM
import Definitions.hex_49.hex_61.Def_XiaoAffineDiag_encodings
import Definitions.hex_5a.hex_f9.Def_XiaoAffineDiag_fOut

open Matrix

namespace XiaoAffineDiag

/-- **Theorem 7** (Observable expectation estimation; arXiv:2610.03605v1, SM p. 8, PDF p. 15;
Eq. (8), p. 4). Complete-syndrome setting: checks `M_1, …, M_m` generating the output reference
group (`Π^out_0 = Π_0`), input reference generators `G_j` with `Π^in_0 = ∏_j (I + G_j)/2`,
`U Π^in_0 U† = Π^out_0` (Eq. (6)), Pauli corrections with `Q_s Π_s Q_s† = Π_0`.

1. (Eq. (8)) The corrected expectation `⟨O⟩_out = Σ_e p_e Σ_s Tr(O Q_s Π_s ρ_e Π_s Q_s†)` equals
   `Σ_{e,s} p_e ⟨Ω|C_e† C_s† Π^in_0 O^in Π^in_0 C_s C_e|Ω⟩` (for every operator `O`, every noise
   law and every layered affine–diagonal circuit, of any level, so that `U` is unitary).
2. Every `O ∈ XD(2)_n` is `e^{iϕ}` times an operator in the normal form (S41).
3. One randomized word-RAM program, given `(n, C, S, G, M, o)` for a layered `AD(3)` circuit `C`, a
   tableau `S` of the initial stabilizer state `|Ω⟩ = Π^in_0|Ω⟩` and an observable `O = e^{iϕ}·o`
   with `o` in normal form, and oracle access to the noise sampler (oracle 0) and to `s ↦ Q_s`
   (oracle 1), halts within `c · (n + m + |C| + T + 1 + #G)^k` steps and outputs a value of finite
   support whose expectation, times `e^{iϕ}`, is exactly `⟨O⟩_out`. -/
theorem theorem_7 :
    (∀ (n m k ℓ : ℕ) (C : Circuit n) (p : PMF (FaultConfig n C.length)) (Ω : Vec n)
        (G : Fin k → PauliString n) (M : Fin m → PauliString n)
        (Q : (Fin m → ZMod 2) → PauliString n) (O : Op n),
        C.IsAD ℓ → IsCommutingHermitian G → IsCommutingHermitian M →
        circuitMat C * refProj G * (circuitMat C)ᴴ = syndProj M 0 →
        IsCorrection M Q →
        correctedObs C p Ω M Q O = eq8 C p Ω G Q O) ∧
    (∀ (n : ℕ), ∀ U ∈ xdLevel n 2, ∃ (ϕ : ℝ) (o : XD2Form n),
        (U : Op n) = Complex.exp (ϕ * Complex.I) • o.mat) ∧
    (∃ P : Program, ∃ c k : ℕ,
      ∀ (n m k' : ℕ) (C : Circuit n) (p : PMF (FaultConfig n C.length))
        (S : Fin n → PauliString n) (Ω : Vec n) (G : Fin k' → PauliString n)
        (M : Fin m → PauliString n) (Q : (Fin m → ZMod 2) → PauliString n)
        (O : UG n) (ϕ : ℝ) (o : XD2Form n),
        C.IsAD 3 → IsStabState S Ω → IsCommutingHermitian G → IsCommutingHermitian M →
        circuitMat C * refProj G * (circuitMat C)ᴴ = syndProj M 0 →
        refProj G *ᵥ Ω = Ω → IsCorrection M Q →
        O ∈ xdLevel n 2 → (O : Op n) = Complex.exp (ϕ * Complex.I) • o.mat →
        RunsWithin (obsOracles p Q) P (initConfig (obsInput C S G M o))
            (c * (instSize m C + k') ^ k) ∧
        (outLaw (obsOracles p Q) P (initConfig (obsInput C S G M o))
            (c * (instSize m C + k') ^ k)).support.Finite ∧
        Complex.exp (ϕ * Complex.I) *
            expectOut (outLaw (obsOracles p Q) P (initConfig (obsInput C S G M o))
              (c * (instSize m C + k') ^ k)) decValue =
          correctedObs C p Ω M Q (O : Op n)) := by sorry

end XiaoAffineDiag
