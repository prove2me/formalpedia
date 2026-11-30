-- Prove2me | Theorems.hex_3a.hex_07.Thm_CompanionTheory_D_gk_HC_adj_ruleD
-- name    : CompanionTheory.D.gk.HC.adj_ruleD
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:29:48.435633+00:00
-- url     : https://prove2.me/theorems/3a07d433-0a61-54d4-969b-fc5b33db5f18
-- title:
--   HC: adj rule D
-- statement:
--   The HC construction uses the adj rule D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/LogNormEstimates.lean#L79-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/LogNormEstimates.lean#L79-L106

import Definitions.hex_4b.hex_ce.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_Clause1
import Definitions.hex_4f.hex_fe.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Upqcpt
import Definitions.hex_1e.hex_4e.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_LogNormEstimates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace ComplexConjugate
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open Formalism.BasicNotions.TH
variable {p q : ℕ} (M : GKMod p q) {H₁ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
variable {M}

theorem CompanionTheory.D.gk.HC.adj_ruleD {ι : M.V →ₗ[ℂ] H₁} (h : SkewD M ι) (Z : Mat p q) (v w : M.V) :
    ⟪ι (M.act Z v), ι w⟫_ℂ = ⟪ι v, ι (M.act (adjZ Z) w)⟫_ℂ := by sorry
