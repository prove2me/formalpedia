-- Prove2me | Theorems.hex_1c.hex_ba.Thm_Young_Hybrid_omega0_eq_zero
-- name    : Young.Hybrid.omega0_eq_zero
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:07.701877+00:00
-- url     : https://prove2.me/theorems/1cbad864-19b2-54a1-acae-cc8a58e8d874
-- title:
--   Lemma omega0_eq_zero (module DyadicPartition)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem omega0_eq_zero {x : ℝ} (hx : x ∉ Set.Ioo (1 / 2 : ℝ) 2) : omega0 x = 0
--   ```
--
--   It is used in the proofs of `Young.Hybrid.formK_eq_zero_of_small`, `Young.Hybrid.norm_pieceTerm_le`, `Young.Hybrid.sum_r_split`, `Young.Hybrid.tsupport_omega0`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `DyadicPartition`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/DyadicPartition.lean#L38-L43

import Definitions.hex_bd.hex_fd.Def_Young_Hybrid_DyadicPartition
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Mathlib

open Finset
open scoped ContDiff
open Young
open Young.Hybrid

theorem Young.Hybrid.omega0_eq_zero {x : ℝ} (hx : x ∉ Set.Ioo (1 / 2 : ℝ) 2) : omega0 x = 0 := by sorry
