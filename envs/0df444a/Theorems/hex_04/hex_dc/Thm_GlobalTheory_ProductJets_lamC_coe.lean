-- Prove2me | Theorems.hex_04.hex_dc.Thm_GlobalTheory_ProductJets_lamC_coe
-- name    : GlobalTheory.ProductJets.lamC_coe
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T19:21:57.803776+00:00
-- url     : https://prove2.me/theorems/04dcb2d2-d1c5-565f-8fbe-7f9a5728862b
-- title:
--   Product Jets: lam C coe
-- statement:
--   The Product Jets construction uses the lam C coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/JetsTorsionTranslatesCmThetaProduct.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/JetsTorsionTranslatesCmThetaProduct.lean#L22-L23

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_44.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionTranslateThetaJetsDenominatorBoundStatement
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_78.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JetsTorsionTranslatesCmThetaProduct
import Theorems.hex_cb.hex_3e.Thm_Formalism_L2_KerInert_Sigma_lamC_coe
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_5a.hex_9b.Thm_GlobalTheory_EvenTheta_lamC_coe
import Theorems.hex_e2.hex_0f.Thm_GlobalTheory_ModelDouble_lamC_coe
import Theorems.hex_f9.hex_8d.Thm_GlobalTheory_SerTransport_lamC_coe
import Theorems.hex_5c.hex_de.Thm_GlobalTheory_ThetaPar_ModelPoint_lamC_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ProductJets
variable {p : ℕ} [Fact p.Prime] {lam : Qbar →+* ℂ_[p]}

theorem GlobalTheory.ProductJets.lamC_coe (x : Qbar) : lamC lam (x : ℂ) = lam x := by sorry
