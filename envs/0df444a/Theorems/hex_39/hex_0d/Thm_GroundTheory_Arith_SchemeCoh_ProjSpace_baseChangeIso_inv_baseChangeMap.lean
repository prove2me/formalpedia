-- Prove2me | Theorems.hex_39.hex_0d.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_baseChangeIso_inv_baseChangeMap
-- name    : GroundTheory.Arith.SchemeCoh.ProjSpace.baseChangeIso_inv_baseChangeMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:39:29.070056+00:00
-- url     : https://prove2.me/theorems/390d2bf9-e518-5cd8-b3cb-a77deddd67ef
-- title:
--   Proj Space: base Change Iso inv base Change Map
-- statement:
--   The Proj Space construction uses the base Change Iso inv base Change Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ProjBaseChangeEmbed.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ProjBaseChangeEmbed.lean#L25-L27

import Mathlib
import Definitions.hex_dc.hex_0c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjBaseChangeTwist
import Definitions.hex_4f.hex_05.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjBaseChangeEmbed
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
universe u
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ} {Y : Scheme.{u}}

theorem GroundTheory.Arith.SchemeCoh.ProjSpace.baseChangeIso_inv_baseChangeMap :
    (baseChangeIso A B n).inv ≫ baseChangeMap A B n = pullback.fst _ _ := by sorry
