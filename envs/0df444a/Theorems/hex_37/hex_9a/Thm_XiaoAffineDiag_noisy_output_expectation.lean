-- Prove2me | Theorems.hex_37.hex_9a.Thm_XiaoAffineDiag_noisy_output_expectation
-- name    : XiaoAffineDiag.noisy_output_expectation
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:41:39.59111+00:00
-- url     : https://prove2.me/theorems/379a41f4-8502-54f6-adef-9a0cdfa1dcfa
-- title:
--   Main result 3 — unbiased polynomial-cost estimators of $\mathcal{XD}^{(2)}_n\supseteq\mathcal P_n$ observables on the noisy output and after postselection
-- statement:
--   Every Pauli operator lies in $\mathcal{XD}^{(2)}_n$, and every $O\in\mathcal{XD}^{(2)}_n$ is $e^{i\phi}$ times an operator in the normal form (S41). Fix one randomized word-RAM program. Give it $(n,C,S,o)$, where $C$ is a layered $\mathcal{AD}^{(3)}$ circuit, $S$ a tableau of the stabilizer input $|\Omega\rangle$, and $O=e^{i\phi}o\in\mathcal{XD}^{(2)}_n$ (in particular any Pauli observable). Give it oracle access to the noise sampler. It halts within $c\,(n+|C|+T+1)^k$, and its output has finite support and expectation exactly the noisy-output expectation $\sum_ep_e\operatorname{Tr}(O\rho_e)$ once multiplied by $e^{i\phi}$. No syndrome projection or recovery is involved.
--
--   **After postselection.** Take the complete-syndrome setting of Theorem 7: Eq. (6) with $\Pi^{\rm out}_0$ the zero-syndrome projector of the checks, Pauli corrections $Q_{\mathbf s}\Pi_{\mathbf s}Q_{\mathbf s}^\dagger=\Pi_0$ and $\Pi^{\rm in}_0|\Omega\rangle=|\Omega\rangle$, together with any acceptance rule $A\subseteq\mathbb Z_2^m$. One randomized word-RAM program, with oracle access to the noise sampler, to $\mathbf s\mapsto Q_{\mathbf s}$ and to $A$, halts on every attempted sample within $c\,(n+m+|C|+T+1+\#G)^k$. It outputs $[0]$ (rejected) or $1$ followed by a value. The probability of acceptance is exactly $\sum_ep_e\sum_{\mathbf s\in A}\Pr(\mathbf s|e)$, and the expectation of the accepted value ($0$ on rejection), multiplied by $e^{i\phi}$, is exactly $\sum_ep_e\sum_{\mathbf s\in A}\operatorname{Tr}(OQ_{\mathbf s}\Pi_{\mathbf s}\rho_e\Pi_{\mathbf s}Q_{\mathbf s}^\dagger)$. Accepted samples therefore have conditional mean exactly the postselected expectation $\langle O\rangle_{\rm acc}$ of Eq. (S39), and the average of a fixed number of accepted samples is unbiased for it.
--
--   Differences from the source:
--   - generalization: Pauli observables → every $O\in\mathcal{XD}^{(2)}_n$; the first clause proves $\mathcal P_n\subseteq\mathcal{XD}^{(2)}_n$; reason: the abstract's "certain Clifford observables, including all Pauli observables"; Pauli observables are the special case
--   - reading: "efficiently evaluating Pauli-observable expectation values … directly on the noisy output" → an unbiased estimator of $\sum_ep_e\operatorname{Tr}(O\rho_e)$ with polynomial cost per sample; reason: under stochastic noise the expectation is an average over fault configurations; the paper evaluates it by Monte Carlo, as in Theorem 7
--   - reading: "efficiently evaluating Pauli-observable expectation values … after … postselection" → a rejection sampler, polynomial per attempted sample, whose acceptance probability and accepted-value expectation are exactly the denominator and numerator of Eq. (S39); reason: the paper estimates $\langle O\rangle_{\rm acc}$ "by averaging a fixed number of accepted sample values" (SM p. 9) in the complete-syndrome setting of Theorem 7; a ratio has no unbiased per-attempt estimator, and conditional on acceptance the sample mean is exactly $\langle O\rangle_{\rm acc}$
--   - encoding: "after complete syndrome projection, Pauli recovery" → covered by Theorem 7 (a separate item), not restated here; reason: Theorem 7 is the paper's statement of that clause
--   - encoding: "efficiently" / "polynomial time" with no cost model fixed → a fixed program of the word RAM of the module `RAM` (unit-cost operations on $O(\log L)$-bit words, longer numbers charged by length), halting on every run within $c\,(n+m+|C|+T+1)^k$ with $c,k$ fixed before all instances; reason: the paper counts unit-cost operations on bits, indices and small-ring entries; one polynomial in the instance size fixed in advance is the meaning of polynomial time
--   - encoding: circuit-level Pauli noise → oracle 0 returns an encoded sample of the noise law; a call costs its query and answer lengths; reason: the noise is given by a sampler
-- source:
--   Xiao, Hangleiter, Bonilla Ataides, Mehta, Menon, Lukin, Gullans, Efficient fidelity simulation of high-rate magic distillation circuits, arXiv:2610.03605v1, list of main results, item 3, p. 2; abstract, p. 1; postselection p. 4 and Eq. (S39), SM p. 9 (PDF p. 16)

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

/-- **Main result 3: Pauli-observable expectation on the noisy output and after postselection**
(arXiv:2610.03605v1, p. 2, list of main results; postselection: p. 4 and Eq. (S39), SM p. 9).
Every Pauli operator lies in `XD(2)_n`; every `O ∈ XD(2)_n` is `e^{iϕ}` times an operator in the
normal form (S41);

* (noisy output) one randomized word-RAM program, given `(n, C, S, o)` for a layered `AD(3)` circuit
  `C`, a tableau `S` of the stabilizer input `|Ω⟩` and an observable `O = e^{iϕ}·o ∈ XD(2)_n` (in
  particular any Pauli observable), with oracle access to the noise sampler, halts within
  `c · (n + |C| + T + 1)^k` steps and outputs a value of finite support whose expectation, times
  `e^{iϕ}`, is exactly the noisy-output expectation `Σ_e p_e Tr(O ρ_e)`;
* (postselection) in the complete-syndrome setting of Theorem 7 (Eq. (6), Pauli corrections
  `Q_s Π_s Q_s† = Π_0`, `Π^in_0|Ω⟩ = |Ω⟩`) with any acceptance rule `A`, one randomized word-RAM
  program with oracle access to the noise sampler, to `s ↦ Q_s` and to `A` halts on every attempted
  sample within `c · (n + m + |C| + T + 1 + #G)^k` steps and outputs `[0]` (rejected) or `1` followed
  by a value; the probability of acceptance is exactly `Σ_e p_e Σ_{s∈A} Pr(s|e)` and the expectation
  of the accepted value (`0` on rejection), times `e^{iϕ}`, is exactly
  `Σ_e p_e Σ_{s∈A} Tr(O Q_s Π_s ρ_e Π_s Q_s†)`. Accepted samples therefore have conditional mean
  exactly the postselected expectation `⟨O⟩_acc` of Eq. (S39), so the average of a fixed number of
  accepted samples is unbiased for it. -/
theorem noisy_output_expectation :
    (∀ n : ℕ, pauliGroup n ⊆ xdLevel n 2) ∧
    (∀ (n : ℕ), ∀ U ∈ xdLevel n 2, ∃ (ϕ : ℝ) (o : XD2Form n),
        (U : Op n) = Complex.exp (ϕ * Complex.I) • o.mat) ∧
    (∃ P : Program, ∃ c k : ℕ,
      ∀ (n : ℕ) (C : Circuit n) (p : PMF (FaultConfig n C.length)) (S : Fin n → PauliString n)
        (Ω : Vec n) (O : UG n) (ϕ : ℝ) (o : XD2Form n),
        C.IsAD 3 → IsStabState S Ω →
        O ∈ xdLevel n 2 → (O : Op n) = Complex.exp (ϕ * Complex.I) • o.mat →
        RunsWithin (noiseOracles p) P (initConfig (noisyInput C S o)) (c * instSize 0 C ^ k) ∧
        (outLaw (noiseOracles p) P (initConfig (noisyInput C S o))
            (c * instSize 0 C ^ k)).support.Finite ∧
        Complex.exp (ϕ * Complex.I) *
            expectOut (outLaw (noiseOracles p) P (initConfig (noisyInput C S o))
              (c * instSize 0 C ^ k)) decValue =
          noisyObs C p Ω (O : Op n)) ∧
    (∃ P : Program, ∃ c k : ℕ,
      ∀ (n m k' : ℕ) (C : Circuit n) (p : PMF (FaultConfig n C.length))
        (S : Fin n → PauliString n) (Ω : Vec n) (G : Fin k' → PauliString n)
        (M : Fin m → PauliString n) (Q : (Fin m → ZMod 2) → PauliString n)
        (acc : (Fin m → ZMod 2) → Bool) (O : UG n) (ϕ : ℝ) (o : XD2Form n),
        C.IsAD 3 → IsStabState S Ω → IsCommutingHermitian G → IsCommutingHermitian M →
        circuitMat C * refProj G * (circuitMat C)ᴴ = syndProj M 0 →
        refProj G *ᵥ Ω = Ω → IsCorrection M Q →
        O ∈ xdLevel n 2 → (O : Op n) = Complex.exp (ϕ * Complex.I) • o.mat →
        RunsWithin (obsAccOracles p Q acc) P (initConfig (obsInput C S G M o))
            (c * (instSize m C + k') ^ k) ∧
        (outLaw (obsAccOracles p Q acc) P (initConfig (obsInput C S G M o))
            (c * (instSize m C + k') ^ k)).support.Finite ∧
        (∀ l ∈ (outLaw (obsAccOracles p Q acc) P (initConfig (obsInput C S G M o))
            (c * (instSize m C + k') ^ k)).support, l = [0] ∨ l.headD 0 = 1) ∧
        expectOut (outLaw (obsAccOracles p Q acc) P (initConfig (obsInput C S G M o))
            (c * (instSize m C + k') ^ k)) (fun l => if l.headD 0 = 1 then 1 else 0) =
          (acceptProb C p Ω M acc : ℂ) ∧
        Complex.exp (ϕ * Complex.I) *
            expectOut (outLaw (obsAccOracles p Q acc) P (initConfig (obsInput C S G M o))
              (c * (instSize m C + k') ^ k))
              (fun l => if l.headD 0 = 1 then decValue l.tail else 0) =
          acceptedObs C p Ω M Q acc (O : Op n)) := by sorry

end XiaoAffineDiag
