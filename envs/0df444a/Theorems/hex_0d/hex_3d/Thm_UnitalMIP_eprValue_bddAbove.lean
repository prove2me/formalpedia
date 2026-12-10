-- Prove2me | Theorems.hex_0d.hex_3d.Thm_UnitalMIP_eprValue_bddAbove
-- name    : UnitalMIP.eprValue_bddAbove
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T09:32:41.428521+00:00
-- url     : https://prove2.me/theorems/0d3d178b-e655-573b-8b63-e5577f546dbe
-- title:
--   Lemma `UnitalMIP.eprValue_bddAbove`
-- statement:
--   The Lean lemma `UnitalMIP.eprValue_bddAbove`, in the vocabulary of the MIP* mission (Dong, Jiang, Qin, Yao, Zhou, arXiv:2609.39318).
--
--   BddAbove {v : ℝ | ∃ (m : ℕ) (SA : X → MIPRE.POVM A (Fin m → Fin 2))
--         (SB : Y → MIPRE.POVM B (Fin m → Fin 2)),
--         v = val G (maxEnt (Fin m → Fin 2)) (povmMats SA) (povmMats SB)}
-- source:
--   arXiv:2609.39318, Section 2 -- bounds and monotonicity for the game values, and the comparison `eprValue <= omegaStar`.

import Definitions.hex_a1.hex_ab.Def_UnitalMIP_omegaInf

open UnitalMIP
open scoped Matrix MatrixOrder ComplexOrder Kronecker

theorem UnitalMIP.eprValue_bddAbove {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : MIPRE.Game X Y A B) : BddAbove {v : ℝ | ∃ (m : ℕ) (SA : X → MIPRE.POVM A (Fin m → Fin 2))
      (SB : Y → MIPRE.POVM B (Fin m → Fin 2)),
      v = val G (maxEnt (Fin m → Fin 2)) (povmMats SA) (povmMats SB)} := by sorry
