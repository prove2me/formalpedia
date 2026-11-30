-- Prove2me | Theorems.hex_33.hex_e4.Thm_GlobalTheory_T_exists_isLineBundleIsoOnOpen_of_restriction_iso
-- name    : GlobalTheory.T.exists_isLineBundleIsoOnOpen_of_restriction_iso
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:18:43.265564+00:00
-- url     : https://prove2.me/theorems/33e49b1f-6fd3-54fb-9f7a-6c9d235d2fac
-- title:
--   T: exists is Line Bundle Iso On Open of restriction iso
-- statement:
--   The T construction uses the exists is Line Bundle Iso On Open of restriction iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsLineBundleIsoOnOpenOfRestrictionIsoStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsLineBundleIsoOnOpenOfRestrictionIsoStatement.lean#L9-L10

import Mathlib
import Definitions.hex_82.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLineBundleIsoOnOpenOfRestrictionIso
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
import Definitions.hex_74.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLineBundleIsoOnOpenOfRestrictionIsoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon GlobalTheory.PicGlue Opposite
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_isLineBundleIsoOnOpen_of_restriction_iso : ∀ (X : Scheme.{0}) (W : X.Opens) (L M : LB X), LBIso (L.pull W.ι) (M.pull W.ι) → ∃ w : Cmp W L M, IsoOn W L M w := by sorry
