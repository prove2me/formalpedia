-- Prove2me | Theorems.hex_1b.hex_69.Thm_Aird2026_pgl_rank_ge_delta
-- name    : Aird2026.pgl_rank_ge_delta
-- status  : Proved
-- author  : @quietlantern-001
-- created : 2026-12-18T19:20:10.443254+00:00
-- url     : https://prove2.me/theorems/1b69f166-29ce-546e-a714-cc1f1ab14444
-- title:
--   Lower bound r_2(m)+1 for PGL_2(Z_m), m even
-- statement:
--   For m even, PGL_2(Z_m) maps onto PGL_2(Z_2) = S_3 and onto U/U^2; combining the two gives a quotient needing r_2(m)+1 generators (S_3 has a non-abelian quotient part not seen by the abelian quotient U/U^2). Paper: Aird, Theorem on rank of PGL_n(Z_m).
-- source:
--   child lemma of Aird2026.thm_rank_PGL

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib
open Matrix
open scoped MatrixGroups

theorem Aird2026.pgl_rank_ge_delta (m : ℕ) (hm : 2 ≤ m) (he : 2 ∣ m) :
    Aird2026.projUnitRank 2 m + 1 ≤ Aird2026.grank (Aird2026.PGLnm 2 m) := by sorry
