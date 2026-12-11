-- Prove2me | Theorems.hex_30.hex_7d.Thm_GlobalTheory_HodgeMultNum_hodgeMult_le_TO
-- name    : GlobalTheory.HodgeMultNum.hodgeMult_le_TO
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T14:23:11.076399+00:00
-- url     : https://prove2.me/theorems/307d5d1d-cb4d-5a0a-8a90-93a3d0c72070
-- title:
--   Hodge Mult Num: hodge Mult le TO
-- statement:
--   The Hodge Mult Num construction uses the hodge Mult le TO property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeLineMultipleLeFamilyThreshold.lean#L43-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeLineMultipleLeFamilyThreshold.lean#L43-L70

import Mathlib
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SingleIndexPlacesAreTwisted
import Definitions.hex_e7.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BadShareSizeBoundsAlongFamilyStatement
import Definitions.hex_32.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLineMultipleLeFamilyThreshold
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.BigTop GlobalTheory.BigOn

theorem GlobalTheory.HodgeMultNum.hodgeMult_le_TO : Closed FamHyp fun Fm _ => ∃ x0 : ℝ, ∀ (x : ℝ) (hx : Fm.x1 < x), x0 ≤ x →
    ∀ ι : Fm.Ix x, 2 * (Fm.D x ι).R.r + 50 * (Fm.D x ι).R.r ^ 2 * ((Fm.D x ι).R.f * ((Fm.D x ι).R.r * (Fm.D x ι).R.r / 4)) + 2 ≤
      (Fm.parT x hx ι).TO := by sorry
