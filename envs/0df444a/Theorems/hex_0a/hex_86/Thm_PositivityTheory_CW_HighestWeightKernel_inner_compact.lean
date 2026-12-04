-- Prove2me | Theorems.hex_0a.hex_86.Thm_PositivityTheory_CW_HighestWeightKernel_inner_compact
-- name    : PositivityTheory.CW.HighestWeightKernel.inner_compact
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:12:21.080991+00:00
-- url     : https://prove2.me/theorems/0a86af04-d8fd-5bac-aa9b-863be6dfb91e
-- title:
--   Highest Weight Kernel: inner compact
-- statement:
--   The Highest Weight Kernel construction uses the inner compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/KTypesFiniteOfHighestWeight.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/KTypesFiniteOfHighestWeight.lean#L14-L17

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_66.hex_e8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_MulMulSubMulMulEqAdd
import Definitions.hex_1e.hex_5a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_KTypesFiniteOfHighestWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.DS (casimirK IsGlRep IsInfUnitary IsKHWVec IsKStableSub adjSign)
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.CW PositivityTheory.CW.HighestWeightKernel
variable {n : ℕ} {ε : Fin n → Bool} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {E : Fin n → Fin n → Module.End ℂ V}

theorem PositivityTheory.CW.HighestWeightKernel.inner_compact (hU : IsInfUnitary ε E) {a b : Fin n} (h : ε a = ε b) (x y : V) :
    ⟪E b a x, y⟫_ℂ = ⟪x, E a b y⟫_ℂ := by sorry
