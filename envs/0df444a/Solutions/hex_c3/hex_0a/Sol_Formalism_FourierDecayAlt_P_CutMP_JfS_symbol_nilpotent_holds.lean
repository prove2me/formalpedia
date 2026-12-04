-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JfS.symbol_nilpotent_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:11:51.723302+00:00
-- url     : https://prove2.me/submissions/ac2ff913-4e6d-478d-b4d9-f744cfde05e9

import Definitions.hex_22.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FltZeroEq
import Definitions.hex_b3.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymbolLevi
import Theorems.hex_8b.hex_63.Thm_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_symbolNil_direct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JfS
namespace Formalism.FourierDecayAlt.P.CutMP.JfS
theorem _root_.solution : SymbolNil := Sym.symbolNil_direct
end Formalism.FourierDecayAlt.P.CutMP.JfS
