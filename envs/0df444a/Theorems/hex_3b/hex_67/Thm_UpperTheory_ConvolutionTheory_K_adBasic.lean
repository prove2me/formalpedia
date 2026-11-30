-- Prove2me | Theorems.hex_3b.hex_67.Thm_UpperTheory_ConvolutionTheory_K_adBasic
-- name    : UpperTheory.ConvolutionTheory.K.adBasic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:12:02.946832+00:00
-- url     : https://prove2.me/theorems/3b677081-63f3-544b-8944-2e3b427e87b4
-- title:
--   K: ad Basic
-- statement:
--   The K construction uses the ad Basic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/AdBasic.lean#L39-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/AdBasic.lean#L39-L77

import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_a1.hex_88.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTransport
import Definitions.hex_3f.hex_a2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AdBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Automorphic GroundTheory.Automorphic.Reduction Formalism.L2.Host

theorem UpperTheory.ConvolutionTheory.K.adBasic :
    ∀ (K : Type) [Field K] [NumberField K], (∀ (σ : K ≃+* K) (x : K), CT.adMap σ (algebraMap K _ x) = algebraMap K _ (σ x)) ∧
      (∀ a, CT.adMap (RingEquiv.refl K) a = a) ∧ ∀ (σ τ : K ≃+* K) a, CT.adMap (σ.trans τ) a = CT.adMap τ (CT.adMap σ a) := by sorry
