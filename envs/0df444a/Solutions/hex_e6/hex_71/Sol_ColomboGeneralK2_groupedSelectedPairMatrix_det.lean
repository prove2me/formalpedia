-- Prove2me | solution 1 for ColomboGeneralK2.groupedSelectedPairMatrix_det
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:29:33.48427+00:00
-- url     : https://prove2.me/submissions/f0594848-d8bf-4182-a960-f20e8f858734

import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Fin
import Definitions.hex_92.hex_d8.Def_ColomboGeneralK2_OddDeBruijnShuffle
import Theorems.hex_05.hex_cd.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_eq_submatrix
import Theorems.hex_55.hex_e5.Thm_ColomboGeneralK2_perfectShufflePerm_sign

set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section
namespace ColomboGeneralK2
theorem _root_.solution {R I : Type*} [CommRing R] {m : Nat}
    (Z : I → Fin (2 * m) → Fin 2 → R) (pairs : List.Vector I m) :
    (groupedSelectedPairMatrix Z pairs).det =
      (-1 : R) ^ (m.choose 2) * (selectedPairMatrix Z pairs).det := by
  rw [groupedSelectedPairMatrix_eq_submatrix, Matrix.det_permute',
    perfectShufflePerm_sign]
  norm_cast
end ColomboGeneralK2
