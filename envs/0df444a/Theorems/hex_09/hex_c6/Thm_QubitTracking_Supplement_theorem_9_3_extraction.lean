-- Prove2me | Theorems.hex_09.hex_c6.Thm_QubitTracking_Supplement_theorem_9_3_extraction
-- name    : QubitTracking.Supplement.theorem_9_3_extraction
-- status  : Disproved
-- author  : @dbenbenn
-- created : 2026-12-03T12:19:57.503149+00:00
-- url     : https://prove2.me/theorems/09c6c52b-bb90-5cd1-99ea-87a06cf7843a
-- title:
--   Theorem 9.3 (extraction soundness part) — entanglement localization with repeated checkpoints
-- statement:
--   There is a universal constant $C > 0$ such that the following holds. Let $n(\lambda), m(\lambda), \Delta(\lambda), \gamma(\lambda)$ satisfy the parameter conditions of Construction 9.2 (`Params92`), let $(L,t)$ be a claimed point with $L \in [-1,1]$, and let $P^*$ be a QPT prover family for the protocol with the schedule `sched92` of Construction 9.2, with acceptance probability $\eta(\lambda)$ (`accProb95`). If $\eta(\lambda) \ge 1/p(\lambda)$ for all $\lambda$, with $p$ polynomially bounded, then there is a negligible $\nu$ such that for every $\lambda$ there is a local extractor on $\mathrm{register}[[L-\Delta, L+\Delta] @ t]$ that succeeds with probability at least $\eta(\lambda)$ and has conditional fidelity at least
--   $$1 - C\left(\frac{\log(1/\eta(\lambda))}{\gamma(\lambda)}\right)^{1/4} - \nu(\lambda)$$
--   with $n(\lambda)$ EPR pairs (`ExtractsAt95`, constant trajectory). The logarithm is natural.
--
--   This is, verbatim, the second conjunct (extraction soundness) of the mission's `QubitTracking.Supplement.theorem_9_3`; the completeness clause and the "in particular" clause of that statement are not part of it. The paper states on p. 63: "The construction in Construction 9.2 is a non-destructive entanglement localization scheme for the state $\sigma = |\mathsf{EPR}\rangle\langle\mathsf{EPR}|^{\otimes n}$ in the classical oracle model with 1-Completeness and $(\beta, \beta', \Delta)$-Extraction Soundness, where $\beta(\lambda,\eta) = 1 - O((\log(1/\eta)/\gamma)^{1/4}) - \mathrm{negl}(\lambda)$, $\beta'(\lambda,\eta) = \eta(\lambda)$."
-- source:
--   Bartusek, Huang, Orshansky, Yuen, How To Track Qubits Through Space and Time (Or: Sailing in a Quantum Boat), STOC 2027 submission 60 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/60.pdf), p. 63-64, Theorem 9.3 (extraction soundness part).

import Definitions.hex_63.hex_bf.Def_QubitTracking_Supplement_sched92

set_option autoImplicit false

namespace QubitTracking.Supplement

theorem theorem_9_3_extraction :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n m : ℕ → ℕ) (Δ : ℕ → ℝ) (γ : ℕ → ℕ), Params92 n m Δ γ →
        ∀ L ∈ Set.Icc (-1 : ℝ) 1, ∀ t : ℝ,
          ∀ P : (l : ℕ) → Prover95 (n l) (m l) l (sched92 L t (Δ l) (γ l)), IsQPT P →
            ∀ p : ℕ → ℕ, PPADSIS.SubexpSIS.PolyBounded p →
              (∀ l, (1 : ℝ) ≤ (p l : ℝ) * accProb95 (P l)) →
                ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
                  ∀ l, ExtractsAt95 (P l) (fun _ => L) (Δ l) t (accProb95 (P l))
                    (1 - C * (Real.log (1 / accProb95 (P l)) / (γ l : ℝ)) ^ (1 / 4 : ℝ)
                      - ν l) := by sorry

end QubitTracking.Supplement
