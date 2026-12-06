-- Prove2me | Theorems.hex_21.hex_9f.Thm_GlobalTheory_FinalJoin_RecordRun_pageRun_record
-- name    : GlobalTheory.FinalJoin.RecordRun.pageRun_record
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:49:09.122481+00:00
-- url     : https://prove2.me/theorems/219faa5f-22ac-51ab-bbd4-36b350f71f12
-- title:
--   Record Run: page Run record
-- statement:
--   The Record Run construction uses the page Run record property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsPageRunRecord.lean#L457-L509
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsPageRunRecord.lean#L457-L509

import Mathlib
import Definitions.hex_56.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_ConclOfInputs4
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_25.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_N0LeNs
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_NusOffLevel
import Definitions.hex_38.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DegreeWeightKappaLePageBound
import Definitions.hex_18.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulRowsScaledWeightLeKappaRows
import Definitions.hex_0b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPageRunRecord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinalJoin GlobalTheory.FinalJoin.RecordRun
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj
open Formalism.MainNotions.Gaps.EtaleWeightGaps.Num GlobalTheory.RunJoin GlobalTheory.RunJoin.Inh GlobalTheory.RunJoin.InhAll GlobalTheory.FinalJoin
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} {j : ℕ}

theorem GlobalTheory.FinalJoin.RecordRun.pageRun_record (T : ParamsT D L P) (hK : DV.KapDef D) (S : SizesAt L) (hCnW : P.CnW = 10)
    (hg : ∀ i, Real.log (D.host.g i) ≤ 9 * L.sc.L + 1) (hx : (10 : ℝ) ^ 60 ≤ L.sc.x)
    (hC : 1000 ≤ T.CP) (hCZ : T.CP ^ 20 ≤ zBase L) (B : WeightFamilies.Prov D) (Q : ModuliIntegralCharts.Prov D) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
    (X : PJ D B Q j) (hO : OPO L B) :
    PageRun L X ⟨10, 20, T.CP, T.eP, T.CP, T.eP, 7⟩ T.CP T.eP L.Ct (kaR T hK j) (lR T hK j) (fR T hK j)
      T.TO T.nP T.nWn (LevelStarExponents.h0 L - 4) := by sorry
