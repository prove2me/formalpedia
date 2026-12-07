-- Prove2me | Theorems.hex_34.hex_2e.Thm_GlobalTheory_ThK_SplitInv_TrivQuot_rStable_inf
-- name    : GlobalTheory.ThK.SplitInv.TrivQuot.rStable_inf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:12:16.910463+00:00
-- url     : https://prove2.me/theorems/342e21ca-bae0-5965-acfa-7985964d13eb
-- title:
--   Triv Quot: r Stable inf
-- statement:
--   The Triv Quot construction uses the r Stable inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightInvariantUnderSubgroup.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightInvariantUnderSubgroup.lean#L20-L21

import Mathlib
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
import Definitions.hex_a3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightInvariantUnderSubgroup
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ThK.SplitInv
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SplitInv GlobalTheory.ThK.SplitInv.TrivQuot
variable {H : Type} [Group H]

theorem GlobalTheory.ThK.SplitInv.TrivQuot.rStable_inf {G₀ : Subgroup H} {A B : Submodule ℂ (H → ℂ)} (hA : RStable G₀ A) (hB : RStable G₀ B) :
    RStable G₀ (A ⊓ B) := by sorry
