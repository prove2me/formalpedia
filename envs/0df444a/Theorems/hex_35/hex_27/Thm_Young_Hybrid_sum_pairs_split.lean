-- Prove2me | Theorems.hex_35.hex_27.Thm_Young_Hybrid_sum_pairs_split
-- name    : Young.Hybrid.sum_pairs_split
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:52.232763+00:00
-- url     : https://prove2.me/theorems/3527d5ea-80a8-5144-85fa-de540f3a9dde
-- title:
--   Definition 4.10 as a re-indexing
-- statement:
--   **Definition 4.10 as a re-indexing**: $Σ_{q_1 \in  A} Σ_{q_2 \in  B} F(q_1, q_2) = Σ_o Σ_{(a, b) admissible} F(a X_1(o), b X_2(o))$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `QSplit`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/QSplit.lean#L226-L284

import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Mathlib

open Finset
open Young
open Young.Hybrid
open scoped Classical

theorem Young.Hybrid.sum_pairs_split {M : Type*} [AddCommMonoid M] (A B : Finset ℕ) (hA : 0 ∉ A)
    (hB : 0 ∉ B) (F : ℕ → ℕ → M) :
    ∑ q₁ ∈ A, ∑ q₂ ∈ B, F q₁ q₂ =
      ∑ o ∈ (A ×ˢ B).image (fun x ↦ outer x.1 x.2),
        ∑ x ∈ (Icc 1 (A.sup id) ×ˢ Icc 1 (B.sup id)).filter (validInner A B o),
          F (x.1 * oX₁ o) (x.2 * oX₂ o) := by sorry
