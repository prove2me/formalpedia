-- Prove2me | Theorems.hex_26.hex_83.Thm_SheetDecomposition_sum_mulVec
-- name    : SheetDecomposition.sum_mulVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:27:09.669534+00:00
-- url     : https://prove2.me/theorems/268307e5-57be-54eb-b5b0-0eb571adf741
-- title:
--   Sheet Decomposition: sum mul Vec
-- statement:
--   The Sheet Decomposition construction uses the sum mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushFibLinkB.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushFibLinkB.lean#L40-L45

import Definitions.hex_e4.hex_8c.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushFibLinkA
import Definitions.hex_e0.hex_89.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushFibLinkB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open GlobalTheory.CompanionTheory.Ar Matrix
variable {Ω₀ Ω Ω₃ V : Type} [Field Ω₀] [Field Ω] [Field Ω₃] [AddCommGroup V] [Module Ω V] {r : ℕ}

theorem SheetDecomposition.sum_mulVec (c bb : Fin r → V) (G : Matrix (Fin r) (Fin r) Ω) (hG : ∀ m, bb m = ∑ l, G l m • c l) (v : Fin r → Ω) :
    ∑ m, v m • bb m = ∑ l, (G *ᵥ v) l • c l := by sorry
