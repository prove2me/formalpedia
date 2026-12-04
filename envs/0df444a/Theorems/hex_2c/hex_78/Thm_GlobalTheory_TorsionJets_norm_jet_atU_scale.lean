-- Prove2me | Theorems.hex_2c.hex_78.Thm_GlobalTheory_TorsionJets_norm_jet_atU_scale
-- name    : GlobalTheory.TorsionJets.norm_jet_atU_scale
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:11:57.751299+00:00
-- url     : https://prove2.me/theorems/2c78127d-9001-54e0-ba69-c3124144ab3f
-- title:
--   Torsion Jets: norm jet at U scale
-- statement:
--   The Torsion Jets construction uses the norm jet at U scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TorsionTranslateThetaJetsDenominatorBound.lean#L65-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TorsionTranslateThetaJetsDenominatorBound.lean#L65-L73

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
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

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

theorem GlobalTheory.TorsionJets.norm_jet_atU_scale (g : GL3Theta.G1 p) (hOk : g.Ok) (hu : ‖((g.C.u : ℂ_[p]ˣ) : ℂ_[p])‖ = 1)
    (G : ℂ → ℂ) (N n : ℕ) (hG : iteratedDeriv n G 0 ∈ Qbar) :
    ‖(n.factorial : ℂ_[p]) * coeff n (subst g.ex (g.atU fun z => G ((N : ℂ) * z)) : PowerSeries ℂ_[p])‖ =
      ‖(N : ℂ_[p])‖ ^ n * ‖lamC g.lam (iteratedDeriv n G 0)‖ := by sorry
