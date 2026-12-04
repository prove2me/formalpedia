-- Prove2me | Theorems.hex_28.hex_ab.Thm_PositivityTheory_RgJS_prime_sum_converges_and_diverges
-- name    : PositivityTheory.RgJS.prime_sum_converges_and_diverges
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:17:26.955359+00:00
-- url     : https://prove2.me/theorems/28ab1aad-1e8e-5077-9acf-68562d6ab415
-- title:
--   Rg JS: prime sum converges and diverges
-- statement:
--   The Rg JS construction uses the prime sum converges and diverges property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/PrimeNonSummability/PrimeSumConvergesAndDiverges.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/PrimeNonSummability/PrimeSumConvergesAndDiverges.lean#L49-L50

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_39.hex_01.Def_GroundTheory_GlobalFields_TateThesis_PrimeZetaPole
import Definitions.hex_96.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_PrimeNonSummability_PrimeSumConvergesAndDiverges
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open PositivityTheory PositivityTheory.RgJS

theorem PositivityTheory.RgJS.prime_sum_converges_and_diverges : PrimeOff := by sorry
