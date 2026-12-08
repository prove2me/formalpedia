-- Prove2me | solution 3 for QEC.Coding.TannerLiftedProduct.lpsEffectiveResiduePrimeAt_eq_sequence
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:09:30.344578+00:00
-- url     : https://prove2.me/submissions/faaef675-4571-4771-b3f7-36eab1241a29

import Definitions.hex_94.hex_bf.Def_QEC_Coding_ExpanderCodes_LPSFamily
import Definitions.hex_76.hex_13.Def_QEC_Coding_ExpanderCodes_LPSEffectiveNormalization
import Definitions.hex_72.hex_8b.Def_QEC_Coding_ExpanderCodes_LPSVertexEnumeration
import Definitions.hex_27.hex_da.Def_QEC_Coding_ExpanderCodes_LPSEffectivePrime
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
theorem solution {p : ℕ}
    (hp : p.Prime) (hp4 : p % 4 = 1) (n : ℕ) :
    lpsEffectiveResiduePrimeAt hp hp4 n = lpsResiduePrimeSequence hp hp4 n := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold lpsEffectiveResiduePrimeAt; try unfold lpsResiduePrimeSequence; first | rfl | omega | ring | norm_num | simp_all | grind)
