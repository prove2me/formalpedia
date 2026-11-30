-- Prove2me | Theorems.hex_0c.hex_10.Thm_GroundTheory_Arith_SchemeCoh_app_resO
-- name    : GroundTheory.Arith.SchemeCoh.app_resO
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:29:31.542482+00:00
-- url     : https://prove2.me/theorems/0c100046-bfe4-4b5e-a814-5eb17d6e9903
-- title:
--   Scheme Coh: app res O
-- statement:
--   The Scheme Coh construction uses the app res O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/ImmersionPush.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/ImmersionPush.lean#L15-L18

import Mathlib
import Definitions.hex_5d.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_Generation
import Definitions.hex_b6.hex_79.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPush
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
universe u
noncomputable section
variable {X Y : Scheme.{u}}

theorem GroundTheory.Arith.SchemeCoh.app_resO (i : X ⟶ Y) {U V : Y.Opens} (h : V ≤ U) (r : Γ(Y, U)) :
    i.app V (resO h r) = resO ((Opens.map i.base).monotone h) (i.app U r) := by sorry
