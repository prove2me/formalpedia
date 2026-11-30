-- Prove2me | Theorems.hex_0d.hex_92.Thm_LateralTheory_CohomologicalPurity_HK_pull_bij
-- name    : LateralTheory.CohomologicalPurity.HK.pull_bij
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:33:20.569428+00:00
-- url     : https://prove2.me/theorems/0d92c185-b07f-573c-9b99-12cb80f864d0
-- title:
--   HK: pull bij
-- statement:
--   The HK construction uses the pull bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcFormalPf.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcFormalPf.lean#L33-L37

import Definitions.hex_fc.hex_8f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcPf
import Definitions.hex_8a.hex_45.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcFormalPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity

theorem LateralTheory.CohomologicalPurity.HK.pull_bij (R : Type) [CommRing R] {K L : Cx R} (f : K ⟶ L) [IsIso f] (F : Shv R) (n : ℤ) :
    Function.Bijective (HK.pull R f F n) := by sorry
