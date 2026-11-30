-- Prove2me | Theorems.hex_04.hex_4a.Thm_CompanionTheory_D_gk_HC_exists_series_A
-- name    : CompanionTheory.D.gk.HC.exists_series_A
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:42:09.273304+00:00
-- url     : https://prove2.me/theorems/044a19eb-c91a-517f-8d8f-010aca971d83
-- title:
--   HC: exists series A
-- statement:
--   The HC construction uses the exists series A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/CommutatorAdjointHolds.lean#L283-L354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/CommutatorAdjointHolds.lean#L283-L354

import Definitions.hex_98.hex_13.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_NilpotentOfPowerTraces
import Definitions.hex_81.hex_09.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_CommutatorAdjointHolds
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
open scoped InnerProductSpace NNReal ENNReal
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}

theorem CompanionTheory.D.gk.HC.exists_series_A {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ) (v : smD ε σ)
    {C : ℝ} (hC : 0 < C) (hb : ∀ W : List (Matrix (Fin n) (Fin n) ℂ),
      ‖((wd ε σ W v : smD ε σ) : H)‖ ≤ C ^ (W.length + 1) * W.length.factorial * (W.map l1).prod) :
    ∃ Φ : (Fin n → Fin n → ℂ) → H, AnalyticAt ℝ Φ 0 ∧
      ∀ᶠ Y in 𝓝 (0 : Fin n → Fin n → ℂ), inG ε (Matrix.of Y) → Φ Y = σ (NormedSpace.exp (Matrix.of Y)) v := by sorry
