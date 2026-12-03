-- Prove2me | Theorems.hex_05.hex_51.Thm_GlobalTheory_FinPtsAway_coeff_continuous
-- name    : GlobalTheory.FinPtsAway.coeff_continuous
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T02:57:59.416492+00:00
-- url     : https://prove2.me/theorems/0551be0f-5563-586d-8065-7444d48ba44b
-- title:
--   Fin Pts Away: coeff continuous
-- statement:
--   The Fin Pts Away construction uses the coeff continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BtOrderEqTopOfEtale.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BtOrderEqTopOfEtale.lean#L22-L25

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_81.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCharpolyCoeffMulLeftFiniteAdelesAwayPStatement
import Definitions.hex_88.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactFiniteAdelesAwayPBoundedDenominatorsStatement
import Definitions.hex_2e.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimePowMulRatEqIntOfIntegralAwayStatement
import Definitions.hex_ca.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BtOrderEqTopOfEtale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.FinPtsAway

theorem GlobalTheory.FinPtsAway.coeff_continuous (p : ℕ) [Fact p.Prime] (G : HTGroup p) (k : ℕ) :
    Continuous fun g : G.GAf => (LinearMap.charpoly (LinearMap.mulLeft (AfP p)
      (((g : (AfP p ⊗[ℚ] G.C)ˣ × (AfP p)ˣ).1 : (AfP p ⊗[ℚ] G.C)ˣ) : AfP p ⊗[ℚ] G.C))).coeff k := by sorry
