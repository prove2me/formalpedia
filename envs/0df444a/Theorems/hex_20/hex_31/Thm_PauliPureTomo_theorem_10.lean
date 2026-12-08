-- Prove2me | Theorems.hex_20.hex_31.Thm_PauliPureTomo_theorem_10
-- name    : PauliPureTomo.theorem_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:07.585624+00:00
-- url     : https://prove2.me/theorems/203141ba-e0f0-5875-a8ae-2a3458f5135f
-- title:
--   Theorem 10 — pure state tomography with $\tilde O(2^n\log(1/\delta)/\varepsilon)$ nonadaptive Pauli bases and time
-- statement:
--   There is a classical-quantum algorithm Tomography$(\varepsilon,\delta)$ (the same programs for every $n$) and absolute constants $C>0$, $k$ such that for every $n\ge1$ and $\varepsilon,\delta\in(0,1)$, with
--   $$B:=C\,2^n\,(n+\log(2/\varepsilon)+1)^k\,\log(2/\delta)/\varepsilon=\tilde O(2^n\log(1/\delta)/\varepsilon):$$
--
--   - a chooser that sees only $(n,\varepsilon,\delta)$ samples at most $B$ Pauli product bases in $\{X,Y,Z\}^n$ before any measurement ($\tilde O(2^n\mathrm{poly}(n)\log(1/\delta)/\varepsilon)$ bases);
--   - one fresh copy of the unknown $n$-qubit pure state $|\psi\rangle$ is measured in each sampled basis;
--   - a post-processor reading the bases and outcomes outputs the $2^n$ amplitudes of an estimate $|\hat\psi\rangle$;
--   - for every pure state $|\psi\rangle$, with probability at least $1-\delta$ the estimate is a unit vector with $|\langle\hat\psi|\psi\rangle|^2\ge1-\varepsilon$;
--   - the total running time (chooser plus post-processor, worst case) is at most $B$.
--
--   Differences from the source:
--   - reading: $\tilde O(2^n\mathrm{poly}(n)\log(1/\delta)/\varepsilon)$ bases and $\tilde O(2^n\log(1/\delta)/\varepsilon)$ time → both $\le C2^n(n+\log(2/\varepsilon)+1)^k\log(2/\delta)/\varepsilon$ with absolute $C,k$; $\varepsilon,\delta\in(0,1)$, $n\ge1$; reason: $\tilde O$ hides polylog factors in $d=2^n$ (so $\mathrm{poly}(n)$) and in $1/\varepsilon$; $\log(1/\delta)$ stays explicit, read as $\log(2/\delta)>0$
--   - encoding: time and space with no cost model fixed → executed instructions and written cells of the published randomized real RAM `MatMulTimeLP`, worst case over the tape; reason: the paper fixes no model; this unit-cost real RAM with a uniform draw per step is the standard one for these bounds (declared in the module `basisSchemeSuccess`/`runFrom`)
--   - encoding: an algorithm that samples bases, measures one copy in each and outputs $|\hat\psi\rangle$ → a chooser program on $[n,\varepsilon,\delta]$ writing the bases, independent product-basis measurements of fresh copies, and a post-processor writing the amplitudes (first qubit most significant); reason: the chooser sees only the parameters, which makes the bases nonadaptive with a law depending only on $(n,\varepsilon,\delta)$
--   - encoding: “outputs an estimate $|\hat\psi\rangle$ satisfying $|\langle\hat\psi|\psi\rangle|^2\ge1-\varepsilon$” → the output vector is a unit vector and has fidelity $\ge1-\varepsilon$; reason: an estimate of a pure state is a pure state; without normalization the fidelity bound would be trivial
--   - encoding: “with probability at least …” → a lower bound on the lower Lebesgue integral over both tapes of the outcome-weighted indicator; reason: no measurability hypothesis is needed and the bound implies the probability bound
-- source:
--   Grewal, Gupta, He, Sen, Singhal, Nearly Time-Optimal Pure State Tomography with Pauli Measurements, arXiv:2601.04444v2, Theorem 10, p. 12 (proof pp. 12–13)

import Mathlib
import Definitions.hex_19.hex_d2.Def_PauliPureTomo_basisSchemeSuccess

set_option autoImplicit false
open scoped BigOperators ComplexConjugate Matrix ComplexOrder ENNReal
open MeasureTheory ProbabilityTheory
noncomputable section

namespace PauliPureTomo
open LindbladTolerant.Testing MatMulTimeLP

/-- Theorem 10, arXiv:2601.04444v2, p. 12 (the main theorem), on the randomized real RAM.
A chooser program, run on `[n, ε, δ]` only, samples `Õ(2^n poly(n) log(1/δ)/ε)` Pauli product
bases in `{X,Y,Z}^n` before any measurement; one fresh copy of the unknown pure state `ψ` is
measured in each; a post-processor reading the bases and outcomes outputs the `2^n` amplitudes of
an estimate `ψ̂`, which is a unit vector with `|⟨ψ̂|ψ⟩|² ≥ 1 − ε` with probability `≥ 1 − δ`,
for every `n`-qubit pure state `ψ`; the total running time is `Õ(2^n log(1/δ)/ε)`. `Õ(f)`
reads `C f (n + log(2/ε) + 1)^k` with absolute `C, k` (it absorbs `poly(n)`). -/
theorem theorem_10 :
    ∃ (Ch Q : Program) (C : ℝ) (k : ℕ), 0 < C ∧
      ∀ n : ℕ, 1 ≤ n → ∀ ε δ : ℝ, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
        ∃ T₁ T₂ : ℕ,
          ((T₁ : ℝ) + T₂) ≤ C * 2 ^ n * ((n : ℝ) + Real.log (2 / ε) + 1) ^ k *
            Real.log (2 / δ) / ε ∧
          RunsWithin Ch [(n : ℝ), ε, δ] T₁ ∧
          BasisPostRunsWithin n Ch Q [(n : ℝ), ε, δ] [] T₁ T₂ ∧
          (∀ ω : Tape, (chosenCount Ch [(n : ℝ), ε, δ] T₁ ω : ℝ) ≤
            C * 2 ^ n * ((n : ℝ) + Real.log (2 / ε) + 1) ^ k * Real.log (2 / δ) / ε) ∧
          ∀ ψ : Vec n, IsUnitVec ψ →
            ENNReal.ofReal (1 - δ) ≤
              basisSchemeSuccess n Ch Q [(n : ℝ), ε, δ] [] T₁ T₂ ψ (fun out =>
                IsUnitVec (readVec n out) ∧ 1 - ε ≤ fidelity (readVec n out) ψ) := by sorry

end PauliPureTomo
