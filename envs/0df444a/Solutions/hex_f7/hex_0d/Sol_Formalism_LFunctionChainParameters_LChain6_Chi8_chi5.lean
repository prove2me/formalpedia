-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LChain6.Chi8.chi5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T10:29:34.619626+00:00
-- url     : https://prove2.me/submissions/f8a30ffa-fedf-42fa-b786-9666a6f5b6be

import Definitions.hex_f8.hex_c2.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_DzDifferentiableOn
import Definitions.hex_8c.hex_f2.Def_Formalism_SizeWindowBrackets_SlopesFromSizeAndCount
import Definitions.hex_11.hex_58.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ChiEightNoRealZeroHypothesis
import Theorems.hex_aa.hex_11.Thm_Formalism_LFunctionChainParameters_LChain6_Chi8_chi_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Filter Topology
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LChain6 Formalism.LFunctionChainParameters.LChain6.Chi8
open Formalism.ZF.ComplexPowerDifferenceIntegral
namespace Formalism.LFunctionChainParameters.LChain6.Chi8
theorem _root_.solution : chi ((5 : ℕ) : ZMod 8) = -1 := by
  rw [chi_apply, show ZMod.χ₈ ((5 : ℕ) : ZMod 8) = -1 by decide]; simp
end Formalism.LFunctionChainParameters.LChain6.Chi8
