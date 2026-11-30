-- Prove2me | Theorems.hex_3c.hex_f4.Thm_Formalism_MainNotions_BridgeLemma_lframe_mem_locP
-- name    : Formalism.MainNotions.BridgeLemma.lframe_mem_locP
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:44:52.904272+00:00
-- url     : https://prove2.me/theorems/3cf4794e-827d-53ae-a7f1-200a7da183c8
-- title:
--   Bridge Lemma: lframe mem loc P
-- statement:
--   The Bridge Lemma construction uses the lframe mem loc P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/LFrame.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/LFrame.lean#L13-L19

import Definitions.hex_ee.hex_cb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdLiftDef
import Definitions.hex_e0.hex_2a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat NumberField Module IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}

theorem Formalism.MainNotions.BridgeLemma.lframe_mem_locP {P : Ideal (𝓞 E)} [P.IsPrime] {M : Submodule (𝓞 E) S.V} {y : S.V} :
    y ∈ Formalism.HermitianLatticesTheory.localization₂ P M ↔ ∃ s : 𝓞 E, s ∉ P ∧ s • y ∈ M := by sorry
