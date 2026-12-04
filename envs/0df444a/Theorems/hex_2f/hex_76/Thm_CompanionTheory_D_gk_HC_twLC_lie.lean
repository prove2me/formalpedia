-- Prove2me | Theorems.hex_2f.hex_76.Thm_CompanionTheory_D_gk_HC_twLC_lie
-- name    : CompanionTheory.D.gk.HC.twLC_lie
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:27:38.409969+00:00
-- url     : https://prove2.me/theorems/2f76d52e-02a6-574e-aaec-39644a07b16b
-- title:
--   HC: tw LC lie
-- statement:
--   The HC construction uses the tw LC lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/AdmissibleVectors.lean#L64-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/AdmissibleVectors.lean#L64-L71

import Definitions.hex_1e.hex_7a.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_PCDesc
import Definitions.hex_d0.hex_c5.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_AdmissibleVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS
open Formalism.BasicNotions.TH (GrpData URep GKMod Mat upq IsKC Eab wtSub hwSub posC)
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
variable {p q : ℕ}

theorem CompanionTheory.D.gk.HC.twLC_lie {E : Fin (p + q) → Fin (p + q) → Module.End ℂ M} (hE : IsGlRep E) (j : ℕ) (X Y : Mat p q) :
    twLC E j (X * Y - Y * X) = twLC E j X * twLC E j Y - twLC E j Y * twLC E j X := by sorry
