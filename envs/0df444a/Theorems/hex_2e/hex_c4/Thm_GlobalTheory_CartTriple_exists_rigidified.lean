-- Prove2me | Theorems.hex_2e.hex_c4.Thm_GlobalTheory_CartTriple_exists_rigidified
-- name    : GlobalTheory.CartTriple.exists_rigidified
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:18:43.864504+00:00
-- url     : https://prove2.me/theorems/2ec413cd-a8f5-5e3c-8824-311360450d9e
-- title:
--   Cart Triple: exists rigidified
-- statement:
--   The Cart Triple construction uses the exists rigidified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/IsPullCubicalOfIso.lean#L33-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/IsPullCubicalOfIso.lean#L33-L56

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_82.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AbelianSchemeCubicalBundleExistsAndMaps
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_0d.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsPullCubicalOfIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CartTriple
variable {S S' : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {G' : Over S'} [GrpObj G'] [IsCommMonObj G']
  {f : S' ⟶ S} {F : G'.left ⟶ G.left}
omit [IsCommMonObj G] [IsCommMonObj G']

theorem GlobalTheory.CartTriple.exists_rigidified (he : eSec G' ≫ F = f ≫ eSec G) (L : RigLB G) (L' : RigLB G')
    (h : LBIso L'.L (L.L.pull F)) : ∃ w : LB.Iso L'.L (L.L.pull F), PGen w ∧
      PMaps w (K := PUnit) (fun _ => eSec G') (fun _ => eSec G) (fun _ => 1) L'.rig L.rig f := by sorry
