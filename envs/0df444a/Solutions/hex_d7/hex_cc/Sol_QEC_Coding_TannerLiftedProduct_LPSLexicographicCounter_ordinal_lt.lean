-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.LPSLexicographicCounter.ordinal_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T06:32:57.703377+00:00
-- url     : https://prove2.me/submissions/2d969fcd-d2c0-4380-9195-1eaa90491068

import Definitions.hex_48.hex_f1.Def_QEC_Coding_BitTuring_UnaryRippleCounterTraversal
import Definitions.hex_72.hex_8b.Def_QEC_Coding_ExpanderCodes_LPSVertexEnumeration
import Definitions.hex_91.hex_de.Def_QEC_Coding_ExpanderCodes_LPSLexicographicCounter
import Theorems.hex_b9.hex_d8.Thm_QEC_Coding_TannerLiftedProduct_lpsResiduePrimeAt_q
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsResiduePrimeAt_q



set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct QEC.Coding.TannerLiftedProduct.LPSLexicographicCounter
open QEC.Coding.BitTuring QEC.Coding.BitTuring.UnaryArithmetic Turing StateTransition FieldProjection
open QEC.Coding.TannerLiftedProduct
namespace QEC.Coding.TannerLiftedProduct.LPSLexicographicCounter
theorem _root_.solution {q:ℕ} (x:Tuple q):ordinal x<q^4:=by
 simpa only [ordinal,coords,List.length_cons,List.length_nil] using QEC.Coding.BitTuring.UnaryArithmetic.RippleCounter.rank_lt q (coords x) (coords_lt x)
end QEC.Coding.TannerLiftedProduct.LPSLexicographicCounter
