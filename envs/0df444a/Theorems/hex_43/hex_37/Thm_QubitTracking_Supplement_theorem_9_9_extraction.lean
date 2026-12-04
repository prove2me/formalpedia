-- Prove2me | Theorems.hex_43.hex_37.Thm_QubitTracking_Supplement_theorem_9_9_extraction
-- name    : QubitTracking.Supplement.theorem_9_9_extraction
-- status  : Disproved
-- author  : @dbenbenn
-- created : 2026-12-03T11:57:25.199597+00:00
-- url     : https://prove2.me/theorems/433720f3-838b-47da-83e3-ee7ce21244dc
-- title:
--   Non-destructive state localization (Construction 9.8): extraction soundness
-- statement:
--   The extraction-soundness half of Theorem 9.9 (p. 70) of "How To Track Qubits Through Space and Time". The paper states that Construction 9.8 "is a non-destructive state localization scheme for $\mathcal S$ in the classical oracle model with $\alpha(\lambda)=1$, $(\beta,\beta',\Delta)$-Extraction Soundness for
--   $$\beta(\lambda,\eta)=1-O\left(\left(\frac{\log(1/\eta)}{\gamma}\right)^{1/4}\right)-\mathsf{negl}(\lambda),\qquad\beta'(\lambda,\eta)=\eta(\lambda),$$
--   and uniqueness parameter $\zeta(\lambda)$", where $\mathcal S$ is a union of orthonormal bases of $n$ qubits. Only the extraction-soundness property is stated here.
--
--   **Statement.** There is a universal constant $C>0$ such that the following holds. Let $n,m,\Delta,\gamma$ satisfy the parameter conditions of Construction 9.8 (`Params92`: $n,m$ polynomially bounded and at least $\lambda$, $0<\Delta(\lambda)\le 1$, and $\gamma(\lambda)\ge 1$ polynomially bounded). For each $\lambda$ let $F_\lambda$ be a union of $k(\lambda)\ge 1$ orthonormal bases of $n(\lambda)$ qubits, the states being $U_{\lambda,j}|x\rangle$ and indexed by $(j,x)$. Let $L\in[-1,1]$ and $t\in\mathbb R$, and let $P^*$ be a QPT prover family for the schedule with checkpoints $t+i\delta$, $\delta=\Delta/(\gamma+2)$, $i=0,\dots,\gamma$. Let $\eta(\lambda)$ be its acceptance probability and assume $p(\lambda)\,\eta(\lambda)\ge 1$ for a polynomially bounded $p$. Then there is a negligible function $\nu$ such that for every $\lambda$ some local extractor, acting on the registers in $[L-\Delta,L+\Delta]$ at time $t$ and seeing the public oracle and the transcripts heard there (but neither the index of the state nor the secret parameters), succeeds with probability at least $\eta(\lambda)$ and has conditional fidelity with the sampled state $|\psi_i\rangle$ at least
--   $$1-C\left(\frac{\log(1/\eta(\lambda))}{\gamma(\lambda)}\right)^{1/4}-\nu(\lambda).$$
--
--   The logarithm is natural. The protocol, the prover model, and the extraction predicate are the published definitions `Prover98`, `accProb98`, `ExtractsAt98` with the schedule `sched92`. This statement is one conjunct of `QubitTracking.Supplement.theorem_9_9`, copied without change.
-- source:
--   Bartusek, Huang, Orshansky, Yuen, How To Track Qubits Through Space and Time (Or: Sailing in a Quantum Boat), STOC 2027 submission 60 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/60.pdf), p. 70, Theorem 9.9, extraction soundness.

import Definitions.hex_63.hex_bf.Def_QubitTracking_Supplement_sched92
import Definitions.hex_bf.hex_16.Def_QubitTracking_Supplement_accProb98

set_option autoImplicit false

open Matrix

namespace QubitTracking.Supplement

theorem theorem_9_9_extraction :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n m : ℕ → ℕ) (Δ : ℕ → ℝ) (γ : ℕ → ℕ), Params92 n m Δ γ →
        ∀ (k : ℕ → ℕ) (F : (l : ℕ) → StateFam (n l) (k l)), (∀ l, 1 ≤ k l) →
          ∀ L ∈ Set.Icc (-1 : ℝ) 1, ∀ t : ℝ,
            ∀ P : (l : ℕ) → Prover98 (n l) (m l) l (sched92 L t (Δ l) (γ l)), IsQPT P →
              ∀ p : ℕ → ℕ, PPADSIS.SubexpSIS.PolyBounded p →
                (∀ l, (1 : ℝ) ≤ (p l : ℝ) * accProb98 (P l) (F l)) →
                  ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
                    ∀ l, ExtractsAt98 (P l) (F l) L (Δ l) t (accProb98 (P l) (F l))
                      (1 - C * (Real.log (1 / accProb98 (P l) (F l)) / (γ l : ℝ)) ^ (1 / 4 : ℝ)
                        - ν l) := by sorry

end QubitTracking.Supplement
