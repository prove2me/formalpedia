-- Prove2me | solution 1 for GlobalTheory.PDivGroup.IsConnecting.sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T06:07:09.507056+00:00
-- url     : https://prove2.me/submissions/609d2c84-ccf5-4e11-82b9-e502de80c2e6

import Mathlib
import Definitions.hex_a8.hex_c9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ConstGen
import Definitions.hex_1d.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DeRhamVectorExtension_93df79d54dfc125a
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_WeilIsGrpPullbackIff
import Definitions.hex_12.hex_94.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsGenThetaOfIsAbelianScheme
import Definitions.hex_3a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubicalOfNormalised
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Theorems.hex_79.hex_87.Thm_GlobalTheory_AffineThickening_Lifts_sub_zero
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent unitOn)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta)
open ReciprocityTheory.ChartRestriction.G.Out (WeilIs)
open GlobalTheory.Cris (dp0)
open GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (G : PDivGroup p R)
variable {G}
namespace GlobalTheory.PDivGroup
namespace IsConnecting
theorem _root_.solution {x x' : G.VecExt} {b b' : G.A 1} (h : G.IsConnecting x b)
    (h' : G.IsConnecting x' b') : G.IsConnecting (x - x') (b - b') := by
  obtain ⟨c, B, rfl, h₁, h₂, rfl⟩ := h
  obtain ⟨c', B', rfl, h₁', h₂', rfl⟩ := h'
  exact ⟨c - c', B - B', rfl, by rw [map_sub, map_sub, h₁, h₁'], by rw [map_sub, h₂, h₂', sub_zero], rfl⟩
end IsConnecting
end GlobalTheory.PDivGroup
