-- Prove2me | Theorems.hex_30.hex_1a.Thm_PvsNP_disjointness_matrix_rank
-- name    : PvsNP.disjointness_matrix_rank
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T19:55:23.66533+00:00
-- url     : https://prove2.me/theorems/301ac95b-34f0-5b6e-ac04-0af93a38734a
-- title:
--   The disjointness matrix on finite subsets has full rank over every field
-- statement:
--   Index a square matrix by all subsets of a finite set. Its entry is one for disjoint row and column subsets and zero otherwise. Over any field its rank equals the number of subsets.
-- source:
--   Communication rank of the induced-matching minor in robust bounds for ordered probe representations.

import Mathlib

theorem PvsNP.disjointness_matrix_rank {F I : Type*} [Field F] [Fintype I] [DecidableEq I] :
    (Matrix.of (fun s t : Finset I => if Disjoint s t then (1 : F) else 0)).rank =
      2 ^ Fintype.card I := by sorry
