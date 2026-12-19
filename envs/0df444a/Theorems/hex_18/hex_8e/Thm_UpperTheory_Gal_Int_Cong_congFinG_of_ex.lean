-- Prove2me | Theorems.hex_18.hex_8e.Thm_UpperTheory_Gal_Int_Cong_congFinG_of_ex
-- name    : UpperTheory.Gal.Int.Cong.congFinG_of_ex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T02:10:20.501504+00:00
-- url     : https://prove2.me/theorems/188ed396-b082-5a15-bd36-6fe8afbdad5c
-- title:
--   Cong: cong Fin G of ex
-- statement:
--   The Cong construction uses the cong Fin G of ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/CongruenceOddLevel/CongFinOddOfLvLac.lean#L13-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/CongruenceOddLevel/CongFinOddOfLvLac.lean#L13-L13

import Definitions.hex_8b.hex_e9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CongruenceOddLevel_NotApartOfOverPair
import Definitions.hex_4c.hex_54.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CongruenceOddLevel_ExistsEllType
import Definitions.hex_cf.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LinearIndependentSimulEigen
import Definitions.hex_b5.hex_ec.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CongruenceOddLevel_CongFinOddOfLvLac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Cong GlobalTheory.CongL GlobalTheory.CongW
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Int UpperTheory.Gal.Int.Cong

theorem UpperTheory.Gal.Int.Cong.congFinG_of_ex (H : WtLacEx) : CongFinG := by sorry
