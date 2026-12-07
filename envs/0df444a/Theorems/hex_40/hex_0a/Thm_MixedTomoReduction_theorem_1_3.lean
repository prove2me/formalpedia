-- Prove2me | Theorems.hex_40.hex_0a.Thm_MixedTomoReduction_theorem_1_3
-- name    : MixedTomoReduction.theorem_1_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:43:53.589494+00:00
-- url     : https://prove2.me/theorems/400a7734-7c33-5af9-b3a7-52efc85e9056
-- title:
--   Efficient mixed state tomography with $n=O((rd+\log(1/\delta))/\varepsilon)$ copies
-- statement:
--   There is an absolute constant $C>0$ such that for all integers $1\le r\le d$, all $\varepsilon,\delta\in(0,1)$ and every
--   $$n\ge C\cdot\frac{rd+\log(1/\delta)}{\varepsilon}$$
--   the following hold.
--
--   1. (**Fidelity guarantee of $\mathrm{Mix}(\mathcal A_{\mathrm{GKKT}})$.**) Let $\rho\in\mathbb C^{d\times d}$ be a state of rank at most $r$. Run $\mathrm{Mix}(\mathcal A_{\mathrm{GKKT}})$ on $\rho^{\otimes n}$: apply a random purification channel $\Phi^{d,r}_{\mathrm{Purify}}$, run the [GKKT20] algorithm of Figure 9 in dimension $D=dr$ with a $\tfrac12$-approximate unitary $(6D+1)$-design on $U(D)$, and output $\hat\rho=\operatorname{tr}_2(|\hat v\rangle\langle\hat v|)$ for a unit top eigenvector $|\hat v\rangle$ of $\hat\rho_{\mathrm{avg}}$. Then with probability at least $1-\delta$, every such $\hat\rho$ satisfies
--   $$F(\rho,\hat\rho)\ge1-\varepsilon,$$
--   with the squared fidelity $F(\rho,\sigma)=\|\rho^{1/2}\sigma^{1/2}\|_1^2$.
--   2. (**Gate efficiency.**) For a fixed finite set of one- and two-qubit gates and a polynomial $p$ (chosen before $d,r,\varepsilon,\delta,n$), some measured algorithm on the $n$ copies with at most $p(n)$ quantum and classical gates outputs a vector $|w\rangle\in\mathbb C^d\otimes\mathbb C^r$ such that, for every state $\rho$ of rank at most $r$, $\hat\rho=\operatorname{tr}_2|w\rangle\langle w|/\langle w|w\rangle$ satisfies $F(\rho,\hat\rho)\ge1-\varepsilon$ with probability at least $1-\delta$.
--
--   This is the first mixed state tomography algorithm that is sample-optimal in all of $d,r,\varepsilon,\delta$ and gate-efficient: mixed state tomography reduces to pure state tomography of a random purification.
--
--   Differences from the source:
--   - reading: n = O((rd + log(1/δ))/ε) → there is an absolute C > 0 such that the conclusion holds for every n ≥ C·(rd + log(1/δ))/ε, for all d ≥ 1 and ε, δ ∈ (0,1); reason: the standard meaning of the O(·) sample bound; C may not depend on d, r, ε, δ and the proofs are monotone in n
--   - generalization: the channel Φ^{d,r}_Purify of Figure 8 → every channel R with IsRPC d r n R (R(ρ^{⊗n}) = E_{|ρ⟩}|ρ⟩⟨ρ|^{⊗n} for every state of rank ≤ r and every purification); reason: the proof uses only the defining property of Theorem 1.1; Φ^{d,r}_Purify satisfies it
--   - generalization: P the approximate t-design of Theorem 4.2 on U(dr), dr a power of two → every probability measure P on U(dr) that is a 1/2-approximate (6·dr+1)-design, any dimension; reason: the statistical argument (Lemmas 4.3, 4.5) uses only the design property; the design of Theorem 4.2 is one such P
--   - generalization: ρ a rank-r state → ρ a state of rank at most r; reason: a state of rank ≤ r has a purification in ℂᵈ ⊗ ℂʳ, which is all the argument uses; rank exactly r is a special case
--   - reading: the output |v̂⟩⟨v̂| for "the" top eigenvector |v̂⟩ of ρ̂_avg → the failure event is that some unit top eigenvector of ρ̂_avg fails the bound (success for every top eigenvector); reason: the top eigenvector is not unique when the top eigenvalue is degenerate; requiring success for every choice is the strongest reading and makes the event independent of a selection
--   - reading: "can be implemented in poly(n) time" (running time = number of one- and two-qubit gates, classical post-processing included, footnote 2) → there are a fixed finite gate set S of unitary one- and two-qubit gates and a polynomial p such that, for every admissible d, r, ε, δ, n, some measured algorithm over S (circuit on the n·⌈log₂ d⌉ input qubits and |0⟩ ancillas, measurement of all qubits, Boolean AND/OR/NOT post-processing, output in signed fixed point) has at most p(n) quantum plus classical gates and itself achieves the success guarantee with probability ≥ 1 − δ; reason: the paper fixes neither the gate set nor the output precision; the proof of Theorem 1.3 shows the implemented algorithm itself succeeds with probability ≥ 1 − δ
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, pp. 4–5, Theorem 1.3 (proof p. 5)

import Mathlib
import Definitions.hex_0f.hex_63.Def_MixedTomoReduction_Schur

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Theorem 1.3 (pp. 4–5): `Mix(A_GKKT)` learns a rank-`r` state of `ℂ^{d×d}` to fidelity `1 − ε` with
probability `1 − δ` from `n = O((rd + log(1/δ))/ε)` copies, and can be implemented in `poly(n)` time.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem theorem_1_3 :
    ∃ C : ℝ, 0 < C ∧ ∃ S : Set QAlgorithms.Gate, IsFiniteQubitGateSet S ∧ ∃ p : Polynomial ℕ,
      ∀ d r : ℕ, 1 ≤ r → r ≤ d → ∀ ε δ : ℝ, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
      ∀ n : ℕ, C * ((r * d : ℝ) + Real.log (1 / δ)) / ε ≤ n →
        (∀ R : QAlgorithms.Superop (Word (Fin d) n) (Word (Fin d × Fin r) n), IsRPC d r n R →
          ∀ P : Measure (Matrix.unitaryGroup (Fin d × Fin r) ℂ),
            IsApproxDesign (1 / 2) (6 * (d * r) + 1) P →
          ∀ ρ : Op (Fin d), QAlgorithms.IsDensityMatrix ρ → ρ.rank ≤ r →
            gkktLaw P n (R (tensorPower n ρ))
                {ω | ∃ v, IsTopEigenvector (gkktAvg ω) v ∧ fidelity ρ (traceB1 (pure v)) < 1 - ε} ≤
              ENNReal.ofReal δ) ∧
        ∃ (w prec : ℕ) (A : QuditAlgo S d n ((d * r) * (2 * (w + 1)))),
          A.WellFormed ∧ A.size ≤ p.eval n ∧
          ∀ ρ : Op (Fin d), QAlgorithms.IsDensityMatrix ρ → ρ.rank ≤ r →
            A.prob (tensorPower n ρ) (fun y =>
              fidelity ρ (traceB1 (normalizedPure
                (fun ij : Fin d × Fin r => decodeVec (d * r) w prec y (finProdFinEquiv ij)))) <
                1 - ε) ≤ δ := by sorry

end MixedTomoReduction
