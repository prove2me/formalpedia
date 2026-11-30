-- Prove2me | Theorems.hex_0e.hex_15.Thm_APFB01_common_turn_unseen_after_of_descends
-- name    : APFB01.common_turn_unseen_after_of_descends
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-14T07:58:34.756321+00:00
-- url     : https://prove2.me/theorems/0e1504e8-f088-47af-ac77-748121f1809a
-- title:
--   Common turn unseen after of descends
-- statement:
--   Assume every equality predicate for the post-map plainAfterTurn profile descends through the pre-map plainAfterTurn quotient. Every common unit turn before the map is then invisible in the post-map profile. hfact is explicit descent on a supplied model profile. This is not full B01 at its original physical domain.
-- source:
--   [{'path': 'Papers/Paper 05 - Quantum Structure - Hilbert Space and Born Rule/Paper_5_Quantum_Structure_Hilbert_Born_Supplement_v7.33.tex', 'locator': '2006-2044'}, {'path': 'source/Theorems/Thm_APFB01_admitted_maps.lean', 'sha256': '6dbd554a9da5fbe35a89ef9ead8c940a9cc384570b5bc18f2398f5215d10c9a2', 'line': 26, 'declaration': 'APFB01.common_turn_unseen_after_of_descends'}, {'path': 'Papers/Paper 01 - The Enforceability of Distinction/Paper_1_Enforceability_of_Distinction_Supplement_v9.28.tex', 'locator': '1054-1067'}]

import Definitions.hex_46.hex_88.Def_APF_B01_DeclaredInput
import Definitions.hex_5d.hex_2e.Def_APFPaper5_K3_HeldMaps
import Theorems.hex_b6.hex_d7.Thm_APFB01_unseen_turn_changes_no_fact
import Theorems.hex_12.hex_a1.Thm_APFPaper5_K3_euler_core
import Theorems.hex_c0.hex_61.Thm_APFPaper5_K3_expand_of_commutes
import Theorems.hex_45.hex_bf.Thm_APFPaper5_K3_commuting_is_combination_of_built
import Theorems.hex_58.hex_97.Thm_APFPaper5_K3_generator_completeness
import Theorems.hex_be.hex_63.Thm_APFPaper5_K3_built_iff
import Theorems.hex_34.hex_07.Thm_APFPaper5_K3_admitted_is_built_or_flipped
import Theorems.hex_f5.hex_25.Thm_APFPaper5_K3_admitted_iff
import Theorems.hex_eb.hex_29.Thm_APFPaper5_K3_generator_completeness_of_halves
import Theorems.hex_a1.hex_f5.Thm_APFPaper5_K3_rateFlip_has_no_admitted_half

set_option autoImplicit false

open APFPaper5.K3 in
theorem APFB01.common_turn_unseen_after_of_descends (T : Held2 → Held2)
    (hfact : ∀ P : ℝ × ℝ × (ℝ × ℝ × ℝ) → Prop,
      APFB01.Descends plainAfterTurn (fun h : Held2 => plainAfterTurn (T h) = P)) :
    CommonTurnUnseenAfter T := by sorry
