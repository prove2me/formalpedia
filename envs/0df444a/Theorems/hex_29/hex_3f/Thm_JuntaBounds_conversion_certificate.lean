-- Prove2me | Theorems.hex_29.hex_3f.Thm_JuntaBounds_conversion_certificate
-- name    : JuntaBounds.conversion_certificate
-- status  : Open
-- author  : @stockfish-soup
-- created : 2026-12-12T23:36:53.561393+00:00
-- url     : https://prove2.me/theorems/293f5ca6-e186-53f5-a62d-f3dffb6f9b0b
-- title:
--   Threshold · Lemma 4.2 · State-conversion certificate
-- statement:
--   For residual size $k$ and $1\le r\le k$, exhibit positive semidefinite query matrices whose distinguishing sum equals the low-state Gram matrix minus the high-state Gram matrix. At intersection size $u$, the difference averages $\lambda_t-\lambda_{k-t}$ for $0\le t<r$, where $\lambda_t=\binom ut/\binom kt$. The diagonal cost is at most $\pi\sqrt{(k-r+1)/r}$.
-- source:
--   Tight Quantum Query Bounds for Learning Threshold Juntas of Known Size (November 2026), Eqs. (15), (23)–(26)

import Mathlib
import Definitions.hex_e8.hex_96.Def_JuntaBounds_Model
open QAlgorithms QuantumLTF.Membership QuantumLTF.Majority JuntaBounds

theorem JuntaBounds.conversion_certificate :
    ∀ n k r : ℕ, 1 ≤ r → r ≤ k → k ≤ n →
      ∃ X : Family n k, (∀ S, (X S).PosSemidef) ∧
        DualCostAtMost X (Real.pi * Real.sqrt (((k:ℝ)-r+1)/r)) ∧
        ∀ A B : ExactSupports n k,
          let u := (A.val ∩ B.val).card
          let lam := fun t : ℕ => (u.choose t : ℝ) / k.choose t
          (∑ S, if thresholdBit r A.val S ≠ thresholdBit r B.val S then X S A B else 0) =
            (∑ t ∈ Finset.range r, (lam t - lam (k-t))) / (r:ℝ) := by sorry
