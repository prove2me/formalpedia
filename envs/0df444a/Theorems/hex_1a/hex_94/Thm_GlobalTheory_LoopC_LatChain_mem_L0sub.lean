-- Prove2me | Theorems.hex_1a.hex_94.Thm_GlobalTheory_LoopC_LatChain_mem_L0sub
-- name    : GlobalTheory.LoopC.LatChain.mem_L0sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:37:02.615499+00:00
-- url     : https://prove2.me/theorems/1a94ff19-f811-5e02-b0ba-e332713dde44
-- title:
--   Lat Chain: mem L0sub
-- statement:
--   The Lat Chain construction uses the mem L0sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LiftedFlagLatticeChainSpans.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LiftedFlagLatticeChainSpans.lean#L38-L40

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_45.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LiftedFlagLatticeChainSpans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.LatChain
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {r : ℕ} {T T' : E} {Λ : Submodule (𝓞 E) S.V}

theorem GlobalTheory.LoopC.LatChain.mem_L0sub {F : LFlag S r T} {x : S.V} (hx : x ∈ Lrep Λ F) (hz : S.hT F.fl.z x = 0) :
    x ∈ L0sub Λ F := by sorry
