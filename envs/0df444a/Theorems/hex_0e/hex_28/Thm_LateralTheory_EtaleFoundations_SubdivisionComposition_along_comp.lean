-- Prove2me | Theorems.hex_0e.hex_28.Thm_LateralTheory_EtaleFoundations_SubdivisionComposition_along_comp
-- name    : LateralTheory.EtaleFoundations.SubdivisionComposition.along_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:30:52.087554+00:00
-- url     : https://prove2.me/theorems/0e28e3c0-c1fa-5e28-ba49-8ba9d44dfa95
-- title:
--   Subdivision Composition: along comp
-- statement:
--   The Subdivision Composition construction uses the along comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/SubdivisionComposition.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/SubdivisionComposition.lean#L21-L24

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

theorem LateralTheory.EtaleFoundations.SubdivisionComposition.along_comp {E : Spc} {U : Scheme.{0}} {N p r : ℕ} (x : Sx E N U)
    (a : SimplexCategory.mk p ⟶ SimplexCategory.mk N) (b : SimplexCategory.mk r ⟶ SimplexCategory.mk p) :
    (x.along a).along b = x.along (b ≫ a) := by sorry
