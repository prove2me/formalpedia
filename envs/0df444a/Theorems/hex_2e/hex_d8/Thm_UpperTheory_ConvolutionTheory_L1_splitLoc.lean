-- Prove2me | Theorems.hex_2e.hex_d8.Thm_UpperTheory_ConvolutionTheory_L1_splitLoc
-- name    : UpperTheory.ConvolutionTheory.L1.splitLoc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:49:03.614381+00:00
-- url     : https://prove2.me/theorems/2ed8696d-af44-5ead-9e27-4ade3651229f
-- title:
--   L1: split Loc
-- statement:
--   The L1 construction uses the split Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/SplitLoc.lean#L212-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/SplitLoc.lean#L212-L215

import Mathlib
import Definitions.hex_33.hex_5f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ThickFrames
import Definitions.hex_22.hex_97.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_SplitLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel
open GroundTheory.Automorphic GroundTheory.Global GroundTheory.Global.SemiLocal PositivityTheory.Rg.Tf.Geo

theorem UpperTheory.ConvolutionTheory.L1.splitLoc :
    UpperTheory.ConvolutionTheory.L1.SplitLoc := by sorry
