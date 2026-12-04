-- Prove2me | Theorems.hex_2f.hex_c5.Thm_CompanionTheory_D_gk_HC_twLC_E
-- name    : CompanionTheory.D.gk.HC.twLC_E
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:22:06.058586+00:00
-- url     : https://prove2.me/theorems/2fc5ff1b-8ab7-54d7-94fc-fc73a182d3c7
-- title:
--   HC: tw LC E
-- statement:
--   The HC construction uses the tw LC E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/AdmissibleVectors.lean#L73-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/AdmissibleVectors.lean#L73-L83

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

theorem CompanionTheory.D.gk.HC.twLC_E (E : Fin (p + q) → Fin (p + q) → Module.End ℂ M) (j : ℕ) (a b : Formalism.BasicNotions.TH.Ix p q) (v : M) :
    twLC E j (Eab a b) v = E (finSumFinEquiv a) (finSumFinEquiv b) v + (if a = b then (j : ℂ) / 2 else 0) • v := by sorry
