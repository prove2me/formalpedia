-- Prove2me | Theorems.hex_33.hex_c7.Thm_CompanionTheory_D_gk_HC_harish_chandra_third_clause
-- name    : CompanionTheory.D.gk.HC.harish_chandra_third_clause
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:45:53.588722+00:00
-- url     : https://prove2.me/theorems/33c76627-3b15-5c40-bc92-8bff9fe0ed90
-- title:
--   HC: harish chandra third clause
-- statement:
--   The HC construction uses the harish chandra third clause property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/BoundedOperators.lean#L110-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/BoundedOperators.lean#L110-L147

import Definitions.hex_d0.hex_c5.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_AdmissibleVectors
import Definitions.hex_24.hex_49.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_BoundedOperators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open Formalism.BasicNotions.TH (GrpData URep GKMod Mat upq KFin)
variable {p q : ℕ} {T : GrpData p q}

theorem CompanionTheory.D.gk.HC.harish_chandra_third_clause (hD : ∀ (p q : ℕ) (T : GrpData p q) (πU : URep T), Dense {x | KFin T πU.π x}) : Clause3 := by sorry
