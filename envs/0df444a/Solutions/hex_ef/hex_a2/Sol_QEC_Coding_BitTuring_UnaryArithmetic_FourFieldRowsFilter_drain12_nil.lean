-- Prove2me | solution 1 for QEC.Coding.BitTuring.UnaryArithmetic.FourFieldRowsFilter.drain12_nil
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T09:10:46.731192+00:00
-- url     : https://prove2.me/submissions/d23d55f6-b22a-4b82-996c-e81fba17abf8

import Definitions.hex_4e.hex_6c.Def_QEC_Coding_BitTuring_UnaryPrefixProjection
import Definitions.hex_97.hex_4c.Def_QEC_Coding_BitTuring_FixedLiteral
import Definitions.hex_2e.hex_e3.Def_QEC_Coding_BitTuring_UnaryFieldProjection
import Definitions.hex_d1.hex_56.Def_QEC_Coding_BitTuring_UnaryFourFieldRowsFilter

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BitTuring QEC.Coding.BitTuring.UnaryArithmetic QEC.Coding.BitTuring.UnaryArithmetic.FourFieldRowsFilter
open QEC.Coding.BitTuring Turing StateTransition
variable (P:Machine)
namespace QEC.Coding.BitTuring.UnaryArithmetic.FourFieldRowsFilter
theorem _root_.solution (f:Bool) (h:Option Bool) (I O C B:List Bool) :
 TM2.step (program P) (cfg P 12 f h I O [] C B)=some (cfg P 13 f none I O [] C B):=by
 simp [TM2.step,program,cfg,TM2.stepAux,DrainInput.tapes,setHead]
end QEC.Coding.BitTuring.UnaryArithmetic.FourFieldRowsFilter
