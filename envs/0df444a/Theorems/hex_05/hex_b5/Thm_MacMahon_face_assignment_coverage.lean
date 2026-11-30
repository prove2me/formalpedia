-- Prove2me | Theorems.hex_05.hex_b5.Thm_MacMahon_face_assignment_coverage
-- name    : MacMahon.face_assignment_coverage
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:58:23.422393+00:00
-- url     : https://prove2.me/theorems/05b5d9d0-ba7a-50a6-b4b3-503a08b04c14
-- title:
--   Mac Mahon: face assignment coverage
-- statement:
--   Every assignment of six distinct nonzero colours is represented by the tableau.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Submission.lean#L14-L27
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Submission.lean#L14-L27

module
public import Definitions.hex_2e.hex_bf.Def_MacMahon_Theorems
public import Definitions.hex_e9.hex_7b.Def_MacMahon_Submission
set_option autoImplicit true
@[expose] public section
public section
open MacMahon

theorem MacMahon.face_assignment_coverage (f : Fin 6 → Fin 7) (hi : Function.Injective f)
    (hn : ∀ d, f d ≠ 0) :
    ∃ i j : Label, i ≠ j ∧ ∃ r : Fin 24,
      ∀ d : Fin 6, f d = faceColours i j (rotations r d) := by sorry
