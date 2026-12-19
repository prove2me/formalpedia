-- Prove2me | Theorems.hex_33.hex_0e.Thm_UpperTheory_integrable_mul_conj_of_moderateGrowth_of_cuspidal
-- name    : UpperTheory.integrable_mul_conj_of_moderateGrowth_of_cuspidal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T01:03:54.110651+00:00
-- url     : https://prove2.me/theorems/330e39e9-ef09-59dc-a95f-cda84964c433
-- title:
--   Upper Theory: integrable mul conj of moderate Growth of cuspidal
-- statement:
--   The Upper Theory construction uses the integrable mul conj of moderate Growth of cuspidal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/IntegrableMulConjOfModerateGrowthOfCuspidal.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/IntegrableMulConjOfModerateGrowthOfCuspidal.lean#L8-L16

import Definitions.hex_9d.hex_b7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CapRDefs
import Definitions.hex_2b.hex_98.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_ContinuousLev
import Definitions.hex_2f.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_UmgOps
import Definitions.hex_e1.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_RapidDecay
import Definitions.hex_5c.hex_03.Def_Development_AutomorphicArithmetic_WhittakerHecke_IntegrableMulConjOfModerateGrowthOfCuspidal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace UpperTheory.ConvolutionTheory.BW

theorem UpperTheory.integrable_mul_conj_of_moderateGrowth_of_cuspidal :
    ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (r : ℕ) (Φ ψ : Sm E r), 0 < r → Umg Φ → Umg ψ → Cusp ψ.1 →
          Integrable (fun y => onQ Φ.1 y * starRingEnd ℂ (onQ ψ.1 y)) (muQ E r) := by sorry
