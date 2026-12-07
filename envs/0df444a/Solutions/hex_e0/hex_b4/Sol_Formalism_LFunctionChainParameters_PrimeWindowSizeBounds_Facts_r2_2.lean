-- Prove2me | solution 2 for Formalism.LFunctionChainParameters.PrimeWindowSizeBounds.Facts.r2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:25.237001+00:00
-- url     : https://prove2.me/submissions/a3c8fd83-f6a5-4efb-815b-95a0be4c3a81

import Definitions.hex_8c.hex_51.Def_Formalism_SizeWindowBrackets_WindowSettingSatisfiable
import Definitions.hex_74.hex_45.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_AdmissibleSchurLemma
import Definitions.hex_76.hex_2f.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_OneLeThresholdMulPowers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
open Finset Classical
open Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.LErr
open Formalism.LFunctionChainParameters.PrimeWindowSizeBounds.Facts
variable {P : Par} {e K z u E X S sb v w8 : ℝ} (F : Facts P e K z u E X S sb v w8)
include F
theorem solution : (P.x ^ 2)⁻¹ = P.x⁻¹ ^ 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
