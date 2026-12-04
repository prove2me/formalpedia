-- Prove2me | Theorems.hex_21.hex_f3.Thm_CompanionTheory_D_gk_HC_isKC_mulC
-- name    : CompanionTheory.D.gk.HC.isKC_mulC
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:46:54.761067+00:00
-- url     : https://prove2.me/theorems/21f3148f-548c-56fb-a0e6-c664e8c1b471
-- title:
--   HC: is KC mul C
-- statement:
--   The HC construction uses the is KC mul C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/PCDesc.lean#L218-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/PCDesc.lean#L218-L221

import Definitions.hex_4b.hex_ce.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_Clause1
import Definitions.hex_8c.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_DjCurveA
import Definitions.hex_77.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpFromBlocks
import Definitions.hex_1e.hex_7a.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_PCDesc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open Formalism.BasicNotions.TH (GrpData URep GKMod)
variable {p q : ℕ}

theorem CompanionTheory.D.gk.HC.isKC_mulC {A B : Formalism.BasicNotions.TH.Mat p q} (hA : Formalism.BasicNotions.TH.IsKC A) (hB : Formalism.BasicNotions.TH.IsKC B) :
    Formalism.BasicNotions.TH.IsKC (A * B) := by sorry
