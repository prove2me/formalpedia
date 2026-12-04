-- Prove2me | Theorems.hex_0c.hex_14.Thm_P2M_CompanionTheory_D_gk_HC_exists_lift_C_c514486fb95d
-- name    : P2M_CompanionTheory_D_gk_HC_exists_lift_C_c514486fb95d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:43:20.532166+00:00
-- url     : https://prove2.me/theorems/0c14f84d-457d-5519-9726-8205ca034da3
-- title:
--   P2 M Companion Theory D gk HC exists lift C c514486fb95d: P2 M Companion Theory D gk HC exists lift C c514486fb95d
-- statement:
--   The P2 M Companion Theory D gk HC exists lift C c514486fb95d construction uses the P2 M Companion Theory D gk HC exists lift C c514486fb95d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/PCDesc.lean#L111-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/PCDesc.lean#L111-L124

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
variable {p q : ℕ} (T : GrpData p q)

theorem P2M_CompanionTheory_D_gk_HC_exists_lift_C_c514486fb95d {g : Matrix (Fin (p + q)) (Fin (p + q)) ℂ} (hg : g ∈ Formalism.MainNotions.S.UJset (epq p q)) :
    ∃ x : T.G, rx (covC T x) = g := by sorry

alias «CompanionTheory».«D».«gk».«HC».«exists_lift'C» := P2M_CompanionTheory_D_gk_HC_exists_lift_C_c514486fb95d
