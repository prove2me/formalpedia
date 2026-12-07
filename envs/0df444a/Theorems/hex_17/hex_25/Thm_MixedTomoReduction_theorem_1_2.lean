-- Prove2me | Theorems.hex_17.hex_25.Thm_MixedTomoReduction_theorem_1_2
-- name    : MixedTomoReduction.theorem_1_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:24.543194+00:00
-- url     : https://prove2.me/theorems/17251b7d-e4ca-58aa-8353-f190c39ef265
-- title:
--   Efficient pure state tomography with $n=O((d+\log(1/\delta))/\varepsilon)$ copies
-- statement:
--   There is an absolute constant $C>0$ such that for every $d\ge1$, $\varepsilon,\delta\in(0,1)$ and
--   $$n\ge C\cdot\frac{d+\log(1/\delta)}{\varepsilon}$$
--   the following hold.
--
--   1. (**Statistical guarantee of $\mathcal A_{\mathrm{GKKT}}$.**) For every $\tfrac12$-approximate unitary $(6d+1)$-design $P$ on $U(d)$ and every pure state $|\psi\rangle\in\mathbb C^d$: run Figure 9 on $|\psi\rangle^{\otimes n}$; with probability at least $1-\delta$, every unit top eigenvector $|v\rangle$ of $\hat\rho_{\mathrm{avg}}$ satisfies $|\langle v|\psi\rangle|^2\ge1-\varepsilon$.
--   2. (**Efficiency and independent measurements.**) For a fixed finite set of one- and two-qubit gates and a polynomial $p$ (chosen before $d,\varepsilon,\delta,n$), some measured algorithm with at most $p(n)$ quantum and classical gates performs independent measurements across the $n$ copies and, for every pure state $|\psi\rangle$, outputs a nonzero vector $|v\rangle$ with $|\langle v|\psi\rangle|^2\ge(1-\varepsilon)\langle v|v\rangle$ with probability at least $1-\delta$.
--
--   Plugged into the purification reduction, this gives the efficient sample-optimal mixed state algorithm of Theorem 1.3.
--
--   Differences from the source:
--   - reading: n = O((d + log(1/δ))/ε) → there is an absolute C > 0 such that the conclusion holds for every n ≥ C·(d + log(1/δ))/ε, for all d ≥ 1 and ε, δ ∈ (0,1); reason: the standard meaning of the O(·) sample bound; C may not depend on d, r, ε, δ and the proofs are monotone in n
--   - generalization: P the approximate t-design of Theorem 4.2 on U(d), d a power of two → every probability measure P on U(d) that is a 1/2-approximate (6·d+1)-design, any dimension; reason: the statistical argument (Lemmas 4.3, 4.5) uses only the design property; the design of Theorem 4.2 is one such P
--   - reading: the output |v̂⟩⟨v̂| for "the" top eigenvector |v̂⟩ of ρ̂_avg → the failure event is that some unit top eigenvector of ρ̂_avg fails the bound (success for every top eigenvector); reason: the top eigenvector is not unique when the top eigenvalue is degenerate; requiring success for every choice is the strongest reading and makes the event independent of a selection
--   - reading: "can be implemented in poly(n) time" (running time = number of one- and two-qubit gates, classical post-processing included, footnote 2) → there are a fixed finite gate set S of unitary one- and two-qubit gates and a polynomial p such that, for every admissible d, ε, δ, n, some measured algorithm over S (circuit on the n·⌈log₂ d⌉ input qubits and |0⟩ ancillas, measurement of all qubits, Boolean AND/OR/NOT post-processing, output in signed fixed point) has at most p(n) quantum plus classical gates and itself achieves the success guarantee with probability ≥ 1 − δ; reason: the paper fixes neither the gate set nor the output precision; the proof of Theorem 1.3 shows the implemented algorithm itself succeeds with probability ≥ 1 − δ
--   - reading: "performs independent measurements across the copies of |ψ⟩" → the ideal algorithm measures the POVM ⊗ᵢ Vᵢ†|jᵢ⟩⟨jᵢ|Vᵢ with independent Vᵢ; the implementation assigns every ancilla to a copy and every gate acts inside one copy's block (classical post-processing unrestricted); reason: the paper gives no formal definition; this is the circuit-level meaning of unentangled, independent single-copy measurements
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, p. 4, Theorem 1.2 (restated as Theorem 4.7, proof pp. 28–29)

import Mathlib
import Definitions.hex_20.hex_db.Def_MixedTomoReduction_Circuits

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Theorem 1.2 (p. 4): efficient pure state tomography from `n = O((d + log(1/δ))/ε)` copies.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem theorem_1_2 :
    ∃ C : ℝ, 0 < C ∧ ∃ S : Set QAlgorithms.Gate, IsFiniteQubitGateSet S ∧ ∃ p : Polynomial ℕ,
      ∀ d : ℕ, 1 ≤ d → ∀ ε δ : ℝ, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
      ∀ n : ℕ, C * ((d : ℝ) + Real.log (1 / δ)) / ε ≤ n →
        (∀ P : Measure (Matrix.unitaryGroup (Fin d) ℂ), IsApproxDesign (1 / 2) (6 * d + 1) P →
          ∀ ψ : Fin d → ℂ, IsUnitVec ψ →
            gkktLaw P n (tensorPower n (pure ψ))
                {ω | ∃ v, IsTopEigenvector (gkktAvg ω) v ∧ ‖braket v ψ‖ ^ 2 < 1 - ε} ≤
              ENNReal.ofReal δ) ∧
        ∃ (w prec : ℕ) (A : QuditAlgo S d n (d * (2 * (w + 1)))),
          A.WellFormed ∧ A.size ≤ p.eval n ∧ A.IndependentAcrossCopies ∧
          ∀ ψ : Fin d → ℂ, IsUnitVec ψ →
            A.prob (tensorPower n (pure ψ)) (fun y =>
              ¬ (decodeVec d w prec y ≠ 0 ∧
                (1 - ε) * ∑ i, ‖decodeVec d w prec y i‖ ^ 2 ≤
                  ‖braket (decodeVec d w prec y) ψ‖ ^ 2)) ≤ δ := by sorry

end MixedTomoReduction
