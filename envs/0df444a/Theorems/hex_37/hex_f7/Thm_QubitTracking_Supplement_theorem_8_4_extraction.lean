-- Prove2me | Theorems.hex_37.hex_f7.Thm_QubitTracking_Supplement_theorem_8_4_extraction
-- name    : QubitTracking.Supplement.theorem_8_4_extraction
-- status  : Disproved
-- author  : @dbenbenn
-- created : 2026-12-03T12:20:11.712235+00:00
-- url     : https://prove2.me/theorems/37f7efdd-3e9e-5086-a263-79a82a6273b9
-- title:
--   Theorem 8.4 (extraction soundness part) — two-round entanglement localization
-- statement:
--   There is a universal constant $C > 0$ such that the following holds. Let $n(\lambda), m(\lambda), \Delta(\lambda)$ satisfy the parameter conditions of Construction 8.3 (`Params84`), let $(L,t)$ be a claimed point with $L \in [-1,1]$, and let $P^*$ be a QPT prover family for the two-round protocol of Construction 8.3 (schedule `sched83`), failing with probability $\eta(\lambda) = 1 - \mathrm{accProb}(P^*_\lambda)$. Then there is a negligible $\nu$ such that for every $\lambda$ there is a local extractor on $\mathrm{register}[[L-\Delta, L+\Delta] @ t]$ with success probability at least $1$ and fidelity at least
--   $$1 - C\,\eta(\lambda)^{1/4} - \nu(\lambda)$$
--   with $n(\lambda)$ EPR pairs (`ExtractsAt95`, constant trajectory).
--
--   This is, verbatim, the second conjunct (extraction soundness) of the mission's `QubitTracking.Supplement.theorem_8_4`; the completeness and non-destructiveness clause of that statement is not part of it. The paper states on p. 58: "The construction in Construction 8.3 is a non-destructive entanglement localization scheme with 1-Completeness and $(\beta, \Delta)$-Extraction Soundness, where $\beta(\lambda,\eta) = 1 - O(\eta(\lambda)^{1/4}) - \mathrm{negl}(\lambda)$."
-- source:
--   Bartusek, Huang, Orshansky, Yuen, How To Track Qubits Through Space and Time (Or: Sailing in a Quantum Boat), STOC 2027 submission 60 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/60.pdf), p. 58-62, Theorem 8.4 (extraction soundness part).

import Definitions.hex_63.hex_bf.Def_QubitTracking_Supplement_sched92

set_option autoImplicit false

namespace QubitTracking.Supplement

theorem theorem_8_4_extraction :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n m : ℕ → ℕ) (Δ : ℕ → ℝ), Params84 n m Δ →
        ∀ L ∈ Set.Icc (-1 : ℝ) 1, ∀ t : ℝ,
          ∀ P : (l : ℕ) → Prover95 (n l) (m l) l (sched83 L t (Δ l)), IsQPT P →
            ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
              ∀ l, ExtractsAt95 (P l) (fun _ => L) (Δ l) t 1
                (1 - C * (1 - accProb95 (P l)) ^ (1 / 4 : ℝ) - ν l) := by sorry

end QubitTracking.Supplement
