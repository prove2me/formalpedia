-- Prove2me | Theorems.hex_0a.hex_d1.Thm_GlobalTheory_Published_SemiAbelianHomExtension_Edge_isSemiAbelian_unit
-- name    : GlobalTheory.Published.SemiAbelianHomExtension.Edge.isSemiAbelian_unit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:51:19.033053+00:00
-- url     : https://prove2.me/theorems/0ad10f57-f2c6-4c84-b86e-3df87588fc11
-- title:
--   Edge: is Semi Abelian unit
-- statement:
--   The Edge construction uses the is Semi Abelian unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/SemiabelianTori/IsSemiAbelianUnit.lean#L70-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/SemiabelianTori/IsSemiAbelianUnit.lean#L70-L71

import Mathlib
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_30.hex_ff.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_IsSemiAbelianUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.SemiAbelianHomExtension GlobalTheory.Published.SemiAbelianHomExtension.Edge
open GlobalTheory.ExtUnique

theorem GlobalTheory.Published.SemiAbelianHomExtension.Edge.isSemiAbelian_unit (S : Scheme.{0}) : IsSemiAbelian (𝟙_ (Over S)) := by sorry
