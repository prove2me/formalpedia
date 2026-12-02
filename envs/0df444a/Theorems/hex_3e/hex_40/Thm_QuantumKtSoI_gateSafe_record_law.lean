-- Prove2me | Theorems.hex_3e.hex_40.Thm_QuantumKtSoI_gateSafe_record_law
-- name    : QuantumKtSoI.gateSafe_record_law
-- status  : Proved
-- author  : @fl-39
-- created : 2026-12-01T16:31:52.854769+00:00
-- url     : https://prove2.me/theorems/3e40aeb8-192e-5b53-b591-bfd23d72880e
-- title:
--   Record law for gate-safe quantum Turing machines
-- statement:
--   Establishes the record law (Lemma 3.3) under the minimal gate-safety hypothesis `GateSafe M` (that gate states act on pairwise distinct qubit tapes), without requiring full `Machine.Valid`.
--
--   Let $M$ be a multi-tape quantum Turing machine satisfying `GateSafe M`. Then:
--
--   1. For every state vector $\varphi$ and classical record $r$, the single-step evolution preserves squared norm on the record slice: $\|\operatorname{step}(\operatorname{proj}_r(\varphi))\|^2 = \|\operatorname{proj}_r(\varphi)\|^2$.
--   2. Summing over all records $r$ occurring in the support of $\varphi$ preserves total squared norm: $\sum_r \|\operatorname{step}(\operatorname{proj}_r(\varphi))\|^2 = \|\varphi\|^2$.
--   3. For every input $x \in \{0,1\}^*$, record prefix $\rho$, and extension length $u \in \mathbb{N}$, the branch weights of all $u$-step extensions sum to the prefix weight: $\sum_{\nu \in \operatorname{extSeqs}(x,\rho,u)} \|\psi_{\rho\nu}\|^2 = \|\psi_\rho\|^2$.
--   4. For every input $x$ and step horizon $s \in \mathbb{N}$, the squared norms of all length-$s$ branches sum to $1$: $\sum_{\rho \in \operatorname{recSeqs}(x,s)} \|\psi_\rho\|^2 = 1$.
--   5. Single-step projection-and-evolution preserves `ClassicalAgree`.
--   6. Every reachable branch $\psi_\rho$ satisfies `ClassicalAgree`.
--
--   This generalization is reused in the analyses of sequencing (`lemma_3_9`) and majority repetition (`lemma_3_10`), because compiled `ampMachine` instances are gate-safe and reachable-safe even when unreachable scanned tuples violate `Machine.Valid`.
--
--   **Formalization Note** Stated over `Definitions.Def_QuantumKtSoI_RunSafe` inside `namespace QuantumKtSoI`.
-- source:
--   Myrisiotis, Failure of Symmetry of Information for Quantum Computations (STOC 2027 submission, held version sha256 6616571c...), Section 3 (pp. 22-28), Lemma 3.3 generalized for Lemmas 3.9 and 3.10

import Mathlib
import Definitions.hex_1c.hex_fc.Def_QuantumKtSoI_RunSafe

open Classical

namespace QuantumKtSoI

theorem gateSafe_record_law {M : Machine} (hM : GateSafe M) :
    (∀ (φ : M.Config →₀ ℂ) (r : M.Record),
      M.sqNorm (M.step (M.proj r φ)) = M.sqNorm (M.proj r φ)) ∧
    (∀ (φ : M.Config →₀ ℂ),
      ∑ r ∈ φ.support.image Machine.Config.record, M.sqNorm (M.step (M.proj r φ)) = M.sqNorm φ) ∧
    (∀ (x : List Bool) (ρ : List M.Record) (u : ℕ),
      ∑ ν ∈ M.extSeqs x ρ u, M.sqNorm (M.branch x (ρ ++ ν)) = M.sqNorm (M.branch x ρ)) ∧
    (∀ (x : List Bool) (s : ℕ),
      ∑ ρ ∈ M.recSeqs x s, M.sqNorm (M.branch x ρ) = 1) ∧
    (∀ (φ : M.Config →₀ ℂ), ClassicalAgree φ → ∀ (r : M.Record),
      ClassicalAgree (M.step (M.proj r φ))) ∧
    (∀ (x : List Bool) (ρ : List M.Record), ClassicalAgree (M.branch x ρ)) := by sorry

end QuantumKtSoI
