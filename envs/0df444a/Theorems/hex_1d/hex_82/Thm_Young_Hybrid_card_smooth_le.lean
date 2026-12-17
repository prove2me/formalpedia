-- Prove2me | Theorems.hex_1d.hex_82.Thm_Young_Hybrid_card_smooth_le
-- name    : Young.Hybrid.card_smooth_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:15.6356+00:00
-- url     : https://prove2.me/theorems/1d8251aa-66c3-5ee5-bcd8-256b35d134a1
-- title:
--   Smooth numbers are rare
-- statement:
--   **Smooth numbers are rare**: $#{g \le  Q : g is n-smooth} \le  C (n Q)^\varepsilon $.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Multiplicity`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Multiplicity.lean#L97-L193

import Definitions.hex_7f.hex_41.Def_Young_Hybrid_Multiplicity
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Mathlib

open Finset Real
open Young
open Young.Hybrid

theorem Young.Hybrid.card_smooth_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n Q : ℕ, n ≠ 0 →
      (#((Icc 1 Q).filter fun g ↦ g.primeFactors ⊆ n.primeFactors) : ℝ) ≤
        C * (n : ℝ) ^ ε * (Q : ℝ) ^ ε := by sorry
