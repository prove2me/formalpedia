-- Prove2me | Theorems.hex_08.hex_d0.Thm_GlobalTheory_Forms_level_le_level_of_dvd
-- name    : GlobalTheory.Forms.level_le_level_of_dvd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:29:36.537526+00:00
-- url     : https://prove2.me/theorems/08d05a67-2a29-5272-8672-a4938597a629
-- title:
--   Forms: level le level of dvd
-- statement:
--   The Forms construction uses the level le level of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/GlActionMemBalFormsOfSemilinear.lean#L741-L745
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/GlActionMemBalFormsOfSemilinear.lean#L741-L745

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.Forms
variable {Y Y' : Type*} [AddCommGroup Y] [AddCommGroup Y']

theorem GlobalTheory.Forms.level_le_level_of_dvd {M N : ℤ} (h : M ∣ N) (L : Submodule ℤ (Bil Y ℤ)) :
    level N L ≤ level M L := by sorry
