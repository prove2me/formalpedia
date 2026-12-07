-- Prove2me | solution 2 for QEC.Coding.TannerLiftedProduct.lpsEffectiveResiduePrimeAt_eq_sequence
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:18:36.291398+00:00
-- url     : https://prove2.me/submissions/947b21c7-f13b-481b-98fe-840847311300

import Definitions.hex_94.hex_bf.Def_QEC_Coding_ExpanderCodes_LPSFamily
import Definitions.hex_76.hex_13.Def_QEC_Coding_ExpanderCodes_LPSEffectiveNormalization
import Definitions.hex_72.hex_8b.Def_QEC_Coding_ExpanderCodes_LPSVertexEnumeration
import Definitions.hex_27.hex_da.Def_QEC_Coding_ExpanderCodes_LPSEffectivePrime
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
theorem solution {p : ℕ}
    (hp : p.Prime) (hp4 : p % 4 = 1) (n : ℕ) :
    lpsEffectiveResiduePrimeAt hp hp4 n = lpsResiduePrimeSequence hp hp4 n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
