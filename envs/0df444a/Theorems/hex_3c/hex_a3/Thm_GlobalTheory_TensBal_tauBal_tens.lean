-- Prove2me | Theorems.hex_3c.hex_a3.Thm_GlobalTheory_TensBal_tauBal_tens
-- name    : GlobalTheory.TensBal.tauBal_tens
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T05:40:09.937157+00:00
-- url     : https://prove2.me/theorems/3ca359f6-8b39-59f5-81c4-1e393442e6ee
-- title:
--   Tens Bal: tau Bal tens
-- statement:
--   The Tens Bal construction uses the tau Bal tens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorDegenerationTauBalancedOfAdjointIntMatrice.lean#L47-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorDegenerationTauBalancedOfAdjointIntMatrice.lean#L47-L80

import Mathlib
import Definitions.hex_a2.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomOfMulComp
import Definitions.hex_cc.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosVec
import Definitions.hex_88.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStronglyTrivialCubicalThetaFinsuppTensorStatement
import Definitions.hex_3a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStronglyTrivialFormalSumTensorAddStatement
import Definitions.hex_d0.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStronglyTrivialFormalSumTensorNegStatement
import Definitions.hex_15.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStronglyTrivialFormalSumTensorZeroStatement
import Definitions.hex_f4.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiBalanceFormalSumMemSpanCubicalThetaStatement
import Definitions.hex_95.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiBalanceFormalSumPsiValuesEqTauProductStatement
import Definitions.hex_61.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiGeneratorTensorPowerCorrespondsFormalSumStatement
import Definitions.hex_2f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDegenerationTauBalancedOfAdjointIntMatrice
import Theorems.hex_45.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.TensBal
open GlobalTheory.TensAct
open ReciprocityTheory.ChartRestriction.G.DVR (cP cPoint_add)

theorem GlobalTheory.TensBal.tauBal_tens : ∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R) (D D' : DegData R I) {r : ℕ} (W : Matrix (Fin r) (Fin r) ℤ) (T : Tens D.toPre D'.toPre W) (A A' : Matrix (Fin r) (Fin r) ℤ), A.transpose * (W + W.transpose) = (W + W.transpose) * A' → D'.toPre.TauBal (GlobalTheory.TensAct.matAct T A) (GlobalTheory.TensAct.matAct T A') (GlobalTheory.TensAct.latAct T A) (GlobalTheory.TensAct.latAct T A') := by sorry
