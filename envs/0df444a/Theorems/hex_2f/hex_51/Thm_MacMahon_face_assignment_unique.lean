-- Prove2me | Theorems.hex_2f.hex_51.Thm_MacMahon_face_assignment_unique
-- name    : MacMahon.face_assignment_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:58:25.477245+00:00
-- url     : https://prove2.me/theorems/2f51998c-c981-5673-8568-35436f57cf7c
-- title:
--   Mac Mahon: face assignment unique
-- statement:
--   The variety and rotation representing a face assignment are unique.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Submission.lean#L30-L39
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Submission.lean#L30-L39

module
public import Definitions.hex_2e.hex_bf.Def_MacMahon_Theorems
public import Definitions.hex_e9.hex_7b.Def_MacMahon_Submission
set_option autoImplicit true
@[expose] public section
public section
open MacMahon

theorem MacMahon.face_assignment_unique (i j : Label) (hij : i ≠ j)
    (u v : Label) (huv : u ≠ v) (r s : Fin 24)
    (hf : ∀ d : Fin 6, faceColours i j (rotations r d) = faceColours u v (rotations s d)) :
    i = u ∧ j = v ∧ r = s := by sorry
