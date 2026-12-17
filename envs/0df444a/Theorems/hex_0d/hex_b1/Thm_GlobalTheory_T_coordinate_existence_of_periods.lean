-- Prove2me | Theorems.hex_0d.hex_b1.Thm_GlobalTheory_T_coordinate_existence_of_periods
-- name    : GlobalTheory.T.coordinate_existence_of_periods
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:48:42.504857+00:00
-- url     : https://prove2.me/theorems/0db15a85-02ae-523c-9b9a-2ab57b43745d
-- title:
--   T: coordinate existence of periods
-- statement:
--   The T construction uses the coordinate existence of periods property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoordinateExistenceOfPeriodsStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoordinateExistenceOfPeriodsStatement.lean#L10-L11

import Mathlib
import Definitions.hex_87.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordinateExistenceOfPeriods
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_a0.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordinateExistenceOfPeriodsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatJet.An
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.coordinate_existence_of_periods : GlobalTheory.Published.GaussManinPeriods → JetCalc → DiagFrame → CoordEx := by sorry
