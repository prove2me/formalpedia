-- Prove2me | Theorems.hex_07.hex_ae.Thm_LateralTheory_EtaleFoundations_SubdivisionComposition_subint_comp
-- name    : LateralTheory.EtaleFoundations.SubdivisionComposition.subint_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:30:37.328175+00:00
-- url     : https://prove2.me/theorems/07aeee65-6794-5240-afc7-89f7281a9240
-- title:
--   Subdivision Composition: subint comp
-- statement:
--   The Subdivision Composition construction uses the subint comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/SubdivisionComposition.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/SubdivisionComposition.lean#L9-L14

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_f0.hex_bb.Def_Development_EtaleCohomology_TateTwists_EtaleSimplexSubfaceComposition
import Definitions.hex_96.hex_5d.Def_Development_EtaleCohomology_TateTwists_SubdivisionComposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.SubdivisionComposition

theorem LateralTheory.EtaleFoundations.SubdivisionComposition.subint_comp (N j l j' l' : ℕ) (h : j + l ≤ N) (h' : j' + l' ≤ l) :
    SimplexCategory.subinterval j' l' h' ≫ SimplexCategory.subinterval j l h =
      SimplexCategory.subinterval (n := N) (j + j') l' (by omega) := by sorry
