-- Prove2me | Theorems.hex_06.hex_91.Thm_GlobalTheory_Eis_DblModel_hypotheses_inhabited
-- name    : GlobalTheory.Eis.DblModel.hypotheses_inhabited
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:56:50.456113+00:00
-- url     : https://prove2.me/theorems/06913563-11c9-500d-8fe1-b87ae537d55d
-- title:
--   Dbl Model: hypotheses inhabited
-- statement:
--   The Dbl Model construction uses the hypotheses inhabited property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ConstOneMemCuspFormsOfAnisotropic.lean#L24-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ConstOneMemCuspFormsOfAnisotropic.lean#L24-L40

import Mathlib
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_aa.hex_82.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_EisRegularAtOfEisPoleLE
import Definitions.hex_e2.hex_68.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IntegrableOfIsAniso
import Definitions.hex_e7.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsHaarZetaValueAt
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_31.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ConstOneMemCuspFormsOfAnisotropic
import Theorems.hex_55.hex_db.Thm_GlobalTheory_ThetaMean_Model_hypotheses_inhabited

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal ComplexConjugate Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Filter Topology Set Metric MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.Mem.Th (InfF CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.DblModel
variable {D : D7} {V : HSp D}

theorem GlobalTheory.Eis.DblModel.hypotheses_inhabited (D : D7) (n b : ℕ) :
    ∃ (V : HSp D) (a : GL (Fin V.rank) (AE D)) (μ : (AE D)ˣ →* Circle) (θ : InfF D) (A : CptF V) (m : Measure (GA D V)),
      V.rank = n ∧ IsMaj V a ∧ IsHeckeChar D μ ∧ ResEta D μ b ∧ IsInfFam θ ∧ V.SigOK ∧ Cusp.IsCartanFrame V A ∧
        m.IsHaarMeasure ∧ (1 : GA D V → ℂ) ∈ Cusp.A0 θ V A := by sorry
