-- Prove2me | Theorems.hex_21.hex_77.Thm_P2M_LateralTheory_CohomologicalPurity_HK_pull_comp__dfd65af9b879
-- name    : P2M_LateralTheory_CohomologicalPurity_HK_pull_comp__dfd65af9b879
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:33:12.681763+00:00
-- url     : https://prove2.me/theorems/21779245-48b2-4be6-96f6-c17d23842426
-- title:
--   P2 M Lateral Theory Cohomological Purity HK pull comp  dfd65af9b879: P2 M Lateral Theory Cohomological Purity HK pull comp  dfd65af9b879
-- statement:
--   The P2 M Lateral Theory Cohomological Purity HK pull comp  dfd65af9b879 construction uses the P2 M Lateral Theory Cohomological Purity HK pull comp  dfd65af9b879 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcFormalPf.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcFormalPf.lean#L17-L23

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

theorem P2M_LateralTheory_CohomologicalPurity_HK_pull_comp__dfd65af9b879 (R : Type) [CommRing R] {K L M : Cx R} (f : K ⟶ L) (g : L ⟶ M) (F : Shv R) (n : ℤ)
    (x : HK R M F n) : HK.pull R (f ≫ g) F n x = HK.pull R f F n (HK.pull R g F n x) := by sorry

alias «LateralTheory».«CohomologicalPurity».«HK».«pull_comp'» := P2M_LateralTheory_CohomologicalPurity_HK_pull_comp__dfd65af9b879
