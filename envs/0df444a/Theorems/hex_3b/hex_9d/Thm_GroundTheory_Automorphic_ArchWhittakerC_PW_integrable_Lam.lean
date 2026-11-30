-- Prove2me | Theorems.hex_3b.hex_9d.Thm_GroundTheory_Automorphic_ArchWhittakerC_PW_integrable_Lam
-- name    : GroundTheory.Automorphic.ArchWhittakerC.PW.integrable_Lam
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:51:39.549394+00:00
-- url     : https://prove2.me/theorems/3b9de964-bc5d-5c70-b884-7c8be60069cb
-- title:
--   PW: integrable Lam
-- statement:
--   The PW construction uses the integrable Lam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/PeterWeyl.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/PeterWeyl.lean#L48-L50

import Mathlib
import Definitions.hex_34.hex_f7.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_InstMeasurableSpaceU2
import Definitions.hex_44.hex_62.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EqZeroOfForallIntegralCoeff
import Definitions.hex_6b.hex_31.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_PeterWeyl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittakerC
open GroundTheory.Automorphic.ArchWhittakerC.PW
open Matrix MeasureTheory Complex Finset Polynomial
variable (g : U2 → ℂ)
variable {g}

theorem GroundTheory.Automorphic.ArchWhittakerC.PW.integrable_Lam (hg : Continuous g) (q : ℤ) {f : U2 → ℂ} (hf : Continuous f) :
    Integrable (fun k => f k * detU k ^ q * g k) μK := by sorry
