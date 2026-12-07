-- Prove2me | Theorems.hex_17.hex_d7.Thm_AdiabaticQPE_theorem_2
-- name    : AdiabaticQPE.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:59.016647+00:00
-- url     : https://prove2.me/theorems/17d761e7-aefa-5c21-b688-b8c37c699d94
-- title:
--   Theorem 2 — correctness and efficiency of adiabatic quantum phase estimation
-- statement:
--   Fix $q>1$ and a Denjoy–Carleman clock $F$. There are thresholds $C_0^*,C_q^*>0$ such that for all $C_0\ge C_0^*$ and $C_q\ge C_q^*$ there is $K>0$ with the following property. Let $H_S$ be a Hermitian operator on a finite-dimensional system space $\mathbb C^d$ with spectrum in $[0,1)$, let $\varepsilon\in(0,1/2]$ and $\delta\in(0,1)$, and put $m=\lceil\log_2(1/\varepsilon)\rceil$, $\nu=2^{-m-1}$ and
--   $$
--   A=C_qL[\log(e+L)]^q,\qquad L=1+\log\frac{C_0m}{\sqrt\delta}\qquad(20).
--   $$
--   Let $V_A=U_m\cdots U_1$ be the adiabatic evolution under the stage Hamiltonians $H^{(j)}(s)$ (7), each stage run with the schedule (16) for the time $T_{\mathrm{stage}}(A)$. Then:
--
--   1. for every input state $|\psi\rangle_S$ (unit vector),
--   $$
--   \big\|\Pi_{\mathrm{fail}}\,V_A\big(|\psi\rangle_S|+\rangle_A^{\otimes m}\big)\big\|\le\sqrt\delta;
--   $$
--   2. the total interrogation time $T_{\mathrm{tot}}=m\,T_{\mathrm{stage}}(A)$ satisfies
--   $$
--   T_{\mathrm{tot}}\le K\,\frac{\log(1/\varepsilon)}{\varepsilon}\Big(1+\log\frac1\delta+\log\log\frac e\varepsilon\Big)\Big[\log\Big(e+\log\frac1\delta+\log\log\frac e\varepsilon\Big)\Big]^q,
--   $$
--   which is $\tilde O\big(\varepsilon^{-1}\log\delta^{-1}\big)$.
--
--   Thus adiabatic QPE outputs an $\varepsilon$-accurate eigenvalue estimate except with probability $\delta$, with Heisenberg-limited scaling in $\varepsilon$ and only a near-logarithmic overhead in $1/\delta$, matching gate-based QPE up to polylogarithmic factors.
--
--   **Formalization Note** $U_j$ is the value at $T_{\mathrm{stage}}(A)$ of any solution of $i\,dU/dt=H^{(j)}(s(t))U$, $U(0)=I$; ancilla qubit $a_1$ is the most significant bit and $|1\rangle$ means bit $1$. $T_{\mathrm{stage}}(A)=\tfrac A4\Theta_\nu(1)$, which equals $\pi A/(8\nu)$.
--
--   Differences from the source:
--   - generalization: an $n$-qubit system → a system space $\mathbb C^d$ of every finite dimension $d$; reason: $d=2^n$ is the paper's case; the proof never uses the qubit structure of the system
--   - generalization: the fixed Denjoy–Carleman clock $F_q$ → every clock $F$ satisfying `IsDCClock q F` (smooth and monotone on $[0,1]$, $F=0$ near $0$, $F=1$ near $1$, bounds (14)), with the constants chosen after $F$; reason: the paper's constants may depend on the fixed clock (p. 7); Lemma 2 supplies such a clock, so the statement specializes to the paper's
--   - reading: constants $C_0,C_q$ 'sufficiently large depending only on $q$' → thresholds $C_0^*,C_q^*>0$ depending on $q$ and the clock, and every $C_0\ge C_0^*$, $C_q\ge C_q^*$; reason: the proof's choices (Lemma 5, absorbing $C_*$) are monotone; this implies the bare existential
--   - reading: 'input state $|\psi\rangle_S$' → a unit vector $\psi\in\mathbb C^d$; reason: a quantum state is normalized; without it the bound scales by $\|\psi\|$
--   - reading: $T_{\mathrm{tot}}=O(\cdots)=\tilde O(\varepsilon^{-1}\log\delta^{-1})$ → $m\,T_{\mathrm{stage}}(A)\le K(\cdots)$ with one $K$ (depending on $q$, the clock, $C_0$, $C_q$) for all $\varepsilon\in(0,1/2]$, $\delta\in(0,1)$, $d$ and $H_S$; the $\tilde O$ form is not a separate clause; reason: the formal content of the $O(\cdot)$; $\tilde O$ is the paper's informal shorthand
--   - encoding: $\Pi_{\mathrm{fail}}=I-\sum_\alpha\Pi_\alpha\otimes G^{\lambda_\alpha}$ over distinct eigenvalues; $V_A$ the sequential evolution → $\Pi_\alpha$ as sums of rank-one projectors of an orthonormal eigenbasis; $V_A=U_m(T)\cdots U_1(T)$ for every choice of stage propagators; reason: grouping by eigenvalue gives (19); each stage propagator exists and is unique
-- source:
--   Schmidhuber and Lloyd, Adiabatic Quantum Phase Estimation, arXiv:2605.22770v1, Theorem 2, p. 4

import Mathlib
import Definitions.hex_a3.hex_a8.Def_AdiabaticQPE_Clock
import Definitions.hex_be.hex_e9.Def_AdiabaticQPE_TwoLevel
import Definitions.hex_31.hex_29.Def_AdiabaticQPE_Protocol

open Matrix

namespace AdiabaticQPE

/-- **Theorem 2 (Correctness and efficiency)**, arXiv:2605.22770v1, p. 4, Eq. (20).
For `q > 1` and a Denjoy–Carleman clock `F` there are thresholds `C₀*, C_q* > 0` such that for all
`C₀ ≥ C₀*`, `C_q ≥ C_q*` there is `K > 0` with the following property. For every finite-dimensional
system `ℂ^d`, every Hermitian `H_S` with spectrum in `[0, 1)`, every `ε ∈ (0, 1/2]` and
`δ ∈ (0, 1)`, with `m = ⌈log₂(1/ε)⌉`, `ν = 2^{−m−1}`, `L = 1 + log(C₀ m / √δ)` and
`A = C_q L [log(e + L)]^q`:
* for every unit vector `ψ` and every choice of stage propagators `U_j` of `H^{(j)}(s(t))` over
  `[0, T_stage(A)]`, `‖Π_fail V_A (|ψ⟩|+⟩^{⊗m})‖ ≤ √δ`, `V_A = U_m(T) ⋯ U_1(T)`;
* the total interrogation time `T_tot = m T_stage(A)` is at most
  `K (log(1/ε)/ε) (1 + log(1/δ) + log log(e/ε)) [log(e + log(1/δ) + log log(e/ε))]^q`. -/
theorem theorem_2 (q : ℝ) (hq : 1 < q) (F : ℝ → ℝ) (hF : IsDCClock q F) :
    ∃ C₀' Cq' : ℝ, 0 < C₀' ∧ 0 < Cq' ∧ ∀ C₀ Cq : ℝ, C₀' ≤ C₀ → Cq' ≤ Cq →
      ∃ K : ℝ, 0 < K ∧
        ∀ (d : ℕ) (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian),
          (∀ i, 0 ≤ hH.eigenvalues i ∧ hH.eigenvalues i < 1) →
          ∀ ε δ : ℝ, 0 < ε → ε ≤ 1 / 2 → 0 < δ → δ < 1 →
            (∀ ψ : Fin d → ℂ, vecNorm ψ = 1 →
              ∀ U : Fin (qpeBits ε) → ℝ →
                  Matrix (Fin d × (Fin (qpeBits ε) → Fin 2)) (Fin d × (Fin (qpeBits ε) → Fin 2)) ℂ,
                (∀ j, IsPropagator
                  (fun t => stageHam H j (rcSchedule (qpeNu ε) F (qpeA q C₀ Cq ε δ) t)) (U j)
                  (Tstage (qpeNu ε) (qpeA q C₀ Cq ε δ))) →
                vecNorm (failProj hH (qpeBits ε) ε *ᵥ
                  (qpeEvolution U (Tstage (qpeNu ε) (qpeA q C₀ Cq ε δ)) *ᵥ initState ψ)) ≤
                  Real.sqrt δ) ∧
            (qpeBits ε : ℝ) * Tstage (qpeNu ε) (qpeA q C₀ Cq ε δ) ≤
              K * (Real.log (1 / ε) / ε) *
                (1 + Real.log (1 / δ) + Real.log (Real.log (Real.exp 1 / ε))) *
                Real.log (Real.exp 1 + Real.log (1 / δ) + Real.log (Real.log (Real.exp 1 / ε))) ^ q := by sorry

end AdiabaticQPE
