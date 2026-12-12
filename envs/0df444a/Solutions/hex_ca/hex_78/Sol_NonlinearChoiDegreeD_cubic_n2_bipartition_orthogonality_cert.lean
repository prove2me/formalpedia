-- Prove2me | solution 1 for NonlinearChoiDegreeD.cubic_n2_bipartition_orthogonality_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:19:38.570306+00:00
-- url     : https://prove2.me/submissions/0b86adcd-23ed-4a7e-8a52-97f6cadc104e

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem solution :
    let A1 := mat4Bip eHalfV1
    let A2 := mat4Bip eHalfV2
    let G1 := mat4Mul (mat4Trans A1) A1
    let G2 := mat4Mul (mat4Trans A2) A2
    (∀ r c : Fin 4, mat4Mul (mat4Trans A1) A2 r c = 0) ∧
    (∀ r c : Fin 4, mat4Mul A1 (mat4Trans A2) r c = 0) ∧
    (∀ r c : Fin 4, mat4Mul G1 G1 r c = 4 * G1 r c) ∧
    mat4Tr G1 = 4 ∧
    (∀ r c : Fin 4, mat4Mul G2 G2 r c = 4 * G2 r c) ∧
    mat4Tr G2 = 12 := by
  decide
