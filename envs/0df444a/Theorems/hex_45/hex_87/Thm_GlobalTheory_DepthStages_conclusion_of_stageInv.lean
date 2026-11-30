-- Prove2me | Theorems.hex_45.hex_87.Thm_GlobalTheory_DepthStages_conclusion_of_stageInv
-- name    : GlobalTheory.DepthStages.conclusion_of_stageInv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:58:46.458508+00:00
-- url     : https://prove2.me/theorems/4587ce68-7386-584b-9e16-af1124976e85
-- title:
--   Depth Stages: conclusion of stage Inv
-- statement:
--   The Depth Stages construction uses the conclusion of stage Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogFGLDepthStagesLowA.lean#L278-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogFGLDepthStagesLowA.lean#L278-L305

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_5c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFGLDepthStagesLowAImports
import Definitions.hex_49.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypicalCurvesTangentAndBasesStatement
import Definitions.hex_d0.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootExtractionLemmaSheafStatement
import Definitions.hex_2b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GluedBlocksMulInvIntegralUnitDetStatement
import Definitions.hex_35.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootTrickFinsetCurvesBlockInverseStatement
import Definitions.hex_5e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RebasedTypicalCurvesIsBasisStatement
import Definitions.hex_31.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanTangentOfTypeStatement
import Definitions.hex_8a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFGLDepthStagesLowA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh
open GlobalTheory GlobalTheory.DepthStages

theorem GlobalTheory.DepthStages.conclusion_of_stageInv {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d h : ℕ}
    {G : LogFGL v d} {p : ℕ} {ty : Fin d → ZMod h} {j K : ℕ} {γ : Fin d → Fin d → PowerSeries C}
    {dp : Fin d → ℤ} (hI : StageInv G p ty j K γ dp) :
    IsBasis G p ty γ ∧ (∀ a, -1 ≤ dp a ∧ dp a ≤ K) ∧ (∀ a, Odd (ty a).val → dp a = -1) ∧
      (∀ i : ZMod h, Even i.val →
        (Finset.univ.filter fun a => ty a = i ∧ dp a < K).card ≤ (K + 1) * j) ∧
      ∀ a, 0 ≤ dp a → G.lc p (γ a) 1 = 0 ∧
        G.lc p (γ a) 2 ∈ Submodule.span C
          (Set.range fun b : {b // dp a - 1 ≤ dp b} => tangent (γ b.1)) := by sorry
