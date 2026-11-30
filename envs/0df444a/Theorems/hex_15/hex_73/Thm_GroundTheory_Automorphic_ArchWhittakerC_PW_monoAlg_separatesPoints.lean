-- Prove2me | Theorems.hex_15.hex_73.Thm_GroundTheory_Automorphic_ArchWhittakerC_PW_monoAlg_separatesPoints
-- name    : GroundTheory.Automorphic.ArchWhittakerC.PW.monoAlg_separatesPoints
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:17:22.967122+00:00
-- url     : https://prove2.me/theorems/157358ae-fd33-5112-8df1-d26b061f0b60
-- title:
--   PW: mono Alg separates Points
-- statement:
--   The PW construction uses the mono Alg separates Points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/PeterWeyl.lean#L414-L427
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/PeterWeyl.lean#L414-L427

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

theorem GroundTheory.Automorphic.ArchWhittakerC.PW.monoAlg_separatesPoints : (monoAlg.toSubalgebra).SeparatesPoints := by sorry
