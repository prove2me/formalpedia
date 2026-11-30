-- Prove2me | Theorems.hex_14.hex_09.Thm_UpperTheory_ConvolutionTheory_D_nmAlg
-- name    : UpperTheory.ConvolutionTheory.D.nmAlg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:00:33.992793+00:00
-- url     : https://prove2.me/theorems/1409f91c-2f76-539f-b758-2f0a673dbd64
-- title:
--   D: nm Alg
-- statement:
--   The D construction uses the nm Alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/HermitianDescent/RootMapRoot.lean#L204-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/HermitianDescent/RootMapRoot.lean#L204-L222

import Definitions.hex_6b.hex_15.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NormAlmostAll
import Definitions.hex_c3.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GalBase
import Definitions.hex_f9.hex_4b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GalExt
import Definitions.hex_d1.hex_16.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_ConjSep
import Definitions.hex_95.hex_eb.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_RepNmSucc
import Definitions.hex_01.hex_41.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NormProd
import Definitions.hex_ab.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_RootMapRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial NumberField IsDedekindDomain
open scoped TensorProduct

theorem UpperTheory.ConvolutionTheory.D.nmAlg :
    UpperTheory.ConvolutionTheory.D.NmAlg := by sorry
