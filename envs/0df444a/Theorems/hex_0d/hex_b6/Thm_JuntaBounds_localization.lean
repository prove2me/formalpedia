-- Prove2me | Theorems.hex_0d.hex_b6.Thm_JuntaBounds_localization
-- name    : JuntaBounds.localization
-- status  : Open
-- author  : @stockfish-soup
-- created : 2026-12-12T23:36:41.974531+00:00
-- url     : https://prove2.me/theorems/0db65bf9-6d23-53f6-bb22-d96f1e66156a
-- title:
--   Threshold · Lemma 2.2 · Localization
-- statement:
--   Given a known pool $V$ containing at least $\ell$ marked elements, return $L\subsetneq U\subseteq V$ containing respectively $\ell-1$ and $\ell$ marked elements. For each fixed failure allowance in $(0,1)$ the worst-case query count is $O(\log(k+1))$.
-- source:
--   Tight Quantum Query Bounds for Learning Threshold Juntas of Known Size (November 2026), Lemma 2.2

import Mathlib
import Definitions.hex_e8.hex_96.Def_JuntaBounds_Model
open QAlgorithms QuantumLTF.Membership QuantumLTF.Majority JuntaBounds

theorem JuntaBounds.localization :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C : ℝ, 0 < C ∧ ∀ n k l : ℕ, 1 ≤ l → l ≤ k → k ≤ n →
      ∀ V : Finset (Fin n), ∃ (m : ℕ) (U : OracleCircuit gates12 (fun _ : Fin 1 => n+1) m)
        (read : Qubits m → Finset (Fin n) × Finset (Fin n)),
        (U.queryCount 0:ℝ) ≤ C * Real.log ((k:ℝ)+1) ∧
        ∀ A : Finset (Fin n), A.card = k → l ≤ (A ∩ V).card →
          1-δ ≤ probEvent (act (U.unitary fun _ => thresholdOracle l A) (zeroKet m))
            (fun z => (read z).1 ⊂ (read z).2 ∧ (read z).2 ⊆ V ∧
              (A ∩ (read z).1).card = l-1 ∧ (A ∩ (read z).2).card = l) := by sorry
