-- Prove2me | Theorems.hex_39.hex_6c.Thm_LateralTheory_CohomologicalPurity_pull_hom_zero
-- name    : LateralTheory.CohomologicalPurity.pull_hom_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:43:46.625049+00:00
-- url     : https://prove2.me/theorems/396cc262-b534-44e0-aa91-885cbfd5ad30
-- title:
--   Cohomological Purity: pull hom zero
-- statement:
--   The Cohomological Purity construction uses the pull hom zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContBasicPfR.lean#L186-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContBasicPfR.lean#L186-L188

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_3d.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_OffContBasicPfR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity

theorem LateralTheory.CohomologicalPurity.pull_hom_zero (q : ℕ) (n i : ℤ) {X Y : Scheme.{0}} (e : X ≅ Y) (y : Ht q (sch.obj Y) n i)
    (hy : pull _ (sch.map e.hom) (tw q i) n y = 0) : y = 0 := by sorry
