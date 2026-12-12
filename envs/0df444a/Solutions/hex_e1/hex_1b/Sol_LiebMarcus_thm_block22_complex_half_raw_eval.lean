-- Prove2me | solution 1 for LiebMarcus.thm_block22_complex_half_raw_eval
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:46:26.878472+00:00
-- url     : https://prove2.me/submissions/1bec779a-023a-477c-9316-0b123804b38a

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution :
    let z5 : GInt := ⟨5, 0⟩
    let z3 : GInt := ⟨3, 0⟩
    let b11 : GInt := ⟨2, -2⟩
    let b12 : GInt := ⟨2, 2⟩
    let b21 : GInt := ⟨-2, -2⟩
    let b22 : GInt := ⟨-2, 2⟩
    let H : List (List GInt) :=
      [ [z5, z3, b11, b12],
        [z3, z5, b21, b22],
        [GInt.conj b11, GInt.conj b21, z5, z3],
        [GInt.conj b12, GInt.conj b22, z3, z5] ]
    let pH := permGInt H
    pH.im = 0 ∧ pH.re - 34 * 34 = 512 ∧ 2 * (pH.re - 34 * 34) = 32 * 32 := by
  decide
