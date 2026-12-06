-- Prove2me | Theorems.hex_0d.hex_e5.Thm_GlobalTheory_T_baseChange_thetaLiftSatakeParameter_eq_add_segment
-- name    : GlobalTheory.T.baseChange_thetaLiftSatakeParameter_eq_add_segment
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:15:23.520344+00:00
-- url     : https://prove2.me/theorems/0de5dfae-ecf2-5859-9595-85470aed8857
-- title:
--   T: base Change theta Lift Satake Parameter eq add segment
-- statement:
--   The T construction uses the base Change theta Lift Satake Parameter eq add segment property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BaseChangeThetaLiftSatakeParameterEqAddSegmentStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BaseChangeThetaLiftSatakeParameterEqAddSegmentStatement.lean#L12-L13

import Mathlib
import Definitions.hex_3e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BaseChangeThetaLiftSatakeParameterEqAddSegment
import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_e1.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BaseChangeThetaLiftSatakeParameterEqAddSegmentStatement
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil GlobalTheory.SphTheta ValuativeRel Classical
open GlobalTheory.LFun (HasSatU IsSatVecU heckeVec)
open GlobalTheory.LGrp (bcParam extProd)
open GlobalTheory.WeilM (UG IsQuad Darboux symp sbClass SB IsWeilB IsWeilPair TestClass schr dbl diagCols)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalThetaInertPlace (str chi IsUnramAdd)
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.baseChange_thetaLiftSatakeParameter_eq_add_segment : ∀ (q : ℂˣ) (n n' : ℕ), n ≤ n' → ∀ α : Fin (n / 2) → ℂˣ, (bcParam n' (liftPar q n n' α)).map (fun x => ((-1 : ℂˣ) ^ n)⁻¹ * x) = (bcParam n α).map (fun x => ((-1 : ℂˣ) ^ n')⁻¹ * x) + str q ((n' : ℤ) - n) := by sorry
