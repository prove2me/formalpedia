-- Prove2me | Theorems.hex_43.hex_09.Thm_PauliPureTomo_theorem_16
-- name    : PauliPureTomo.theorem_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:32.126927+00:00
-- url     : https://prove2.me/theorems/43099a57-f01a-539e-b4c5-4ab1b709d4bf
-- title:
--   Theorem 16 — time-efficient Frobenius distance to a known pure state
-- statement:
--   There are programs (the same for every $n$) and absolute constants $C>0$, $k$ such that for all $n$, $d=2^n$, $\gamma,\delta\in(0,1)$: a chooser that sees only $(n,\gamma,\delta)$ draws at most $B:=C\,d\,(n+\log(2/\gamma)+1)^k\log(2/\delta)/\gamma^2$ Pauli observables (a nonadaptive Pauli measurement scheme depending only on $d,\gamma,\delta$), each measured on an independent copy of an $n$-qubit mixed state $\rho$; a post-processor that takes the list of the $2^n$ amplitudes of a pure state $|\psi\rangle$ and the outcomes outputs $\hat D\in\mathbb R$ with
--   $$\big|\hat D-\big\|\rho-|\psi\rangle\langle\psi|\big\|_F\big|\le\gamma$$
--   except with probability at most $(\gamma/d)^{10}\delta$, for every $\rho$ and $|\psi\rangle$. The post-processor runs in time at most $B$ (and so does the chooser).
--
--   Differences from the source:
--   - reading: $\tilde O(d\log(1/\delta)/\gamma^2)$ measurements and time → $\le C2^n(n+\log(2/\gamma)+1)^k\log(2/\delta)/\gamma^2$ for the count and each of the two running times, $\gamma,\delta\in(0,1)$; reason: as in Theorem 14
--   - encoding: time and space with no cost model fixed → executed instructions and written cells of the published randomized real RAM `MatMulTimeLP`, worst case over the tape; reason: the paper fixes no model; this unit-cost real RAM with a uniform draw per step is the standard one for these bounds (declared in the module `basisSchemeSuccess`/`runFrom`)
--   - generalization: the running time of the algorithm that reads the amplitudes and the outcomes → also the chooser (the sampling of the scheme) runs in time $\tilde O(d\log(1/\delta)/\gamma^2)$; reason: the Lean conclusion contains the source’s; forgetting the chooser’s time bound gives the source claim
--   - encoding: “with probability at least …” → a lower bound on the lower Lebesgue integral over both tapes of the outcome-weighted indicator; reason: no measurability hypothesis is needed and the bound implies the probability bound
--   - encoding: “a description of $|\psi\rangle$ as a list of $2^n$ amplitudes”, output $\hat D$ → `ampList ψ` (real and imaginary parts, first qubit most significant) as side input; $\hat D$ is the first output cell; reason: fixed I/O layout of the RAM
-- source:
--   Grewal, Gupta, He, Sen, Singhal, Nearly Time-Optimal Pure State Tomography with Pauli Measurements, arXiv:2601.04444v2, Theorem 16, p. 15

import Mathlib
import Definitions.hex_19.hex_d2.Def_PauliPureTomo_basisSchemeSuccess

set_option autoImplicit false
open scoped BigOperators ComplexConjugate Matrix ComplexOrder ENNReal
open MeasureTheory ProbabilityTheory
noncomputable section

namespace PauliPureTomo
open LindbladTolerant.Testing MatMulTimeLP

/-- Theorem 16, arXiv:2601.04444v2, p. 15, on the randomized real RAM: a chooser program
(input `[n, γ, δ]`) draws `Õ(d log(1/δ)/γ²)` Pauli observables, each measured on a fresh copy
of `ρ`; a post-processor reading the `2^n` amplitudes of `ψ` and the outcomes outputs `D̂` with
`|D̂ − ‖ρ − |ψ⟩⟨ψ|‖_F| ≤ γ` except with probability `(γ/d)^{10} δ`, in time `Õ(d log(1/δ)/γ²)`.
`Õ(f)` reads `C f (n + log(2/γ) + 1)^k`. -/
theorem theorem_16 :
    ∃ (Ch Q : Program) (C : ℝ) (k : ℕ), 0 < C ∧
      ∀ (n : ℕ) (γ δ : ℝ), 0 < γ → γ < 1 → 0 < δ → δ < 1 →
        ∃ T₁ T₂ : ℕ,
          (T₁ : ℝ) ≤ C * 2 ^ n * ((n : ℝ) + Real.log (2 / γ) + 1) ^ k * Real.log (2 / δ) / γ ^ 2 ∧
          (T₂ : ℝ) ≤ C * 2 ^ n * ((n : ℝ) + Real.log (2 / γ) + 1) ^ k * Real.log (2 / δ) / γ ^ 2 ∧
          RunsWithin Ch [(n : ℝ), γ, δ] T₁ ∧
          (∀ ω : Tape, (chosenCount Ch [(n : ℝ), γ, δ] T₁ ω : ℝ) ≤
            C * 2 ^ n * ((n : ℝ) + Real.log (2 / γ) + 1) ^ k * Real.log (2 / δ) / γ ^ 2) ∧
          ∀ ψ : Vec n, IsUnitVec ψ →
            ObsPostRunsWithin n Ch Q [(n : ℝ), γ, δ] (ampList ψ) T₁ T₂ ∧
            ∀ ρ : Op (Qubits n), IsDensity ρ →
              ENNReal.ofReal (1 - (γ / 2 ^ n) ^ 10 * δ) ≤
                obsSchemeSuccess n Ch Q [(n : ℝ), γ, δ] (ampList ψ) T₁ T₂ ρ
                  (fun out => |out 0 - hsNorm (ρ - proj ψ)| ≤ γ) := by sorry

end PauliPureTomo
