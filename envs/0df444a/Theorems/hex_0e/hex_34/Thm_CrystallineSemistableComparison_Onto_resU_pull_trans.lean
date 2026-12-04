-- Prove2me | Theorems.hex_0e.hex_34.Thm_CrystallineSemistableComparison_Onto_resU_pull_trans
-- name    : CrystallineSemistableComparison.Onto.resU_pull_trans
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T13:20:30.359475+00:00
-- url     : https://prove2.me/theorems/0e343e1c-7f62-5340-a6fa-660444c1f1da
-- title:
--   Onto: res U pull trans
-- statement:
--   The Onto construction uses the res U pull trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/ZarAbs.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/ZarAbs.lean#L27-L31

import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_a0.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_ZarAbs
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
universe w u v
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R)

theorem CrystallineSemistableComparison.Onto.resU_pull_trans {P₁ P₂ P₃ : ObjectProperty C} (h₁₂ : P₂ ≤ P₁) (h₂₃ : P₃ ≤ P₂) (h₁₃ : P₃ ≤ P₁) (n : ℕ)
    (x : HU F P₁ n) : (resU F h₁₃).pull n x = (resU F h₂₃).pull n ((resU F h₁₂).pull n x) := by sorry
