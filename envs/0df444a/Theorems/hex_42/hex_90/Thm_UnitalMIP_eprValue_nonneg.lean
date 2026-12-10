-- Prove2me | Theorems.hex_42.hex_90.Thm_UnitalMIP_eprValue_nonneg
-- name    : UnitalMIP.eprValue_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T09:31:48.478084+00:00
-- url     : https://prove2.me/theorems/4290ff15-8276-54a8-86e4-6d9264a9deb5
-- title:
--   Lemma `UnitalMIP.eprValue_nonneg`
-- statement:
--   The Lean lemma `UnitalMIP.eprValue_nonneg`, in the vocabulary of the MIP* mission (Dong, Jiang, Qin, Yao, Zhou, arXiv:2609.39318).
--
--   0 ≤ eprValue G
-- source:
--   arXiv:2609.39318, Section 2 -- bounds and monotonicity for the game values, and the comparison `eprValue <= omegaStar`.

import Definitions.hex_a1.hex_ab.Def_UnitalMIP_omegaInf

open UnitalMIP
open scoped Matrix MatrixOrder ComplexOrder Kronecker

theorem UnitalMIP.eprValue_nonneg {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : MIPRE.Game X Y A B) : 0 ≤ eprValue G := by sorry
