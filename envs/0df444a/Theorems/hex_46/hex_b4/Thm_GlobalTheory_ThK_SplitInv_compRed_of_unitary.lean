-- Prove2me | Theorems.hex_46.hex_b4.Thm_GlobalTheory_ThK_SplitInv_compRed_of_unitary
-- name    : GlobalTheory.ThK.SplitInv.compRed_of_unitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:06:42.846771+00:00
-- url     : https://prove2.me/theorems/46b423ca-728a-5aac-a8c6-ba05b2fce6e0
-- title:
--   Split Inv: comp Red of unitary
-- statement:
--   The Split Inv construction uses the comp Red of unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAdmissibleCompletelyReducible.lean#L16-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAdmissibleCompletelyReducible.lean#L16-L178

import Mathlib
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
import Definitions.hex_53.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdmissibleCompletelyReducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ThK.SplitInv
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SplitInv

theorem GlobalTheory.ThK.SplitInv.compRed_of_unitary (H : Type) [Group H] (G₀ : Subgroup H) (S : Submodule ℂ (H → ℂ)) (𝒦 : Set (Subgroup H)) :
    RStable G₀ S → SmAdm G₀ S 𝒦 → Unitary G₀ S → CompRed G₀ S := by sorry
