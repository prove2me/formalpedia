-- Prove2me | Theorems.hex_10.hex_cc.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_cubG
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.val_cubG
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T07:45:06.543758+00:00
-- url     : https://prove2.me/theorems/10cc5974-6dc7-4998-b2bc-690f9fcda54b
-- title:
--   Tor: val cub G
-- statement:
--   The Tor construction uses the val cub G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/CubicalLawRight.lean#L64-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/CubicalLawRight.lean#L64-L65

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_a8.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubicalLawRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
variable [IsCommMonObj A] {L : RigLB A} (c : CubicalStr A L) {T T' : Over S}
attribute [local semireducible] cubG cubφ cubε

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.val_cubG (ρ : T' ⟶ T) {z : T'.left} {J} (hJ : Good L.L z J) (x x' y : T ⟶ A) :
    val (cubG c x x' y) ρ.left z J = cubV c z J (ρ ≫ x) (ρ ≫ x') (ρ ≫ y) := by sorry
