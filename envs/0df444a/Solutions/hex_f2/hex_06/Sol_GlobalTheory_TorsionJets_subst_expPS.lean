-- Prove2me | solution 1 for GlobalTheory.TorsionJets.subst_expPS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:30:07.36077+00:00
-- url     : https://prove2.me/submissions/b480dd62-5353-4a10-9b5b-8d78cb4fe264

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_37.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixedOfContract
import Definitions.hex_7d.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubstMulLogEqNSer
import Definitions.hex_d3.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationCompEqCocycleMul
import Definitions.hex_9c.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormPadicWeierstrassModelAbscissaTwoTorsionLeOne
import Definitions.hex_2c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormJetExpNegMulLe
import Definitions.hex_7c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionTranslateThetaJetsDenominatorBound
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_ae.hex_79.Thm_GlobalTheory_ExpJets_expPS_eq_subst
import Theorems.hex_f5.hex_d8.Thm_P2M_GlobalTheory_ThetaParam_constantCoeff_subst__92d180a64856


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.TorsionJets
open PowerSeries GlobalTheory.ThetaParam
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.TorsionJets
theorem _root_.solution {a F : PowerSeries ℂ_[p]} (ha : constantCoeff a = 0) (hF : constantCoeff F = 0) :
    (subst a (expPS F) : PowerSeries ℂ_[p]) = expPS (subst a F) := by
  rw [GlobalTheory.ExpJets.expPS_eq_subst F hF,
    GlobalTheory.ExpJets.expPS_eq_subst _ (by rw [constantCoeff_subst' ha, hF]),
    subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hF) (HasSubst.of_constantCoeff_zero' ha)]
end GlobalTheory.TorsionJets
