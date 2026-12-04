-- Prove2me | solution 1 for GlobalTheory.RepCompare.root_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:25:21.764515+00:00
-- url     : https://prove2.me/submissions/681e5eec-2449-4657-a6d1-ea77f1898db7

import Mathlib
import Definitions.hex_6c.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSpanAdjoint
import Definitions.hex_ae.hex_2c.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_UnitaryDetClass
import Definitions.hex_81.hex_54.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PushMemHarmK
import Definitions.hex_66.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ColumnMapShift
import Definitions.hex_30.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EqOneOfSameClass
import Definitions.hex_8c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTautologicalMarking
import Definitions.hex_92.hex_21.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIndexIdeal
import Definitions.hex_80.hex_de.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaIsPrincipal
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_96.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ChartCoverFOfSectionBaseChange
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRing
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_1c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaValueExistsUniqueNaturalOfLawsStatement
import Definitions.hex_75.hex_15.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FirstIffSecondAndResiduals

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.RepCompare
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
variable {Xo c} {nab : NabV Xo c} {n : ℕ}
namespace GlobalTheory.RepCompare
theorem _root_.solution {K : Type} [Field K] {ζ ξ : K} (h : ∃ k : ℕ, 0 < k ∧ ζ ^ k = 1) (h' : ∃ k : ℕ, 0 < k ∧ ξ ^ k = 1) :
    ∃ k : ℕ, 0 < k ∧ (ζ * ξ) ^ k = 1 := by
  obtain ⟨k, hk, e⟩ := h
  obtain ⟨j, hj, e'⟩ := h'
  exact ⟨k * j, Nat.mul_pos hk hj, by rw [mul_pow, pow_mul, e, one_pow, one_mul, pow_mul', e', one_pow]⟩
end GlobalTheory.RepCompare
