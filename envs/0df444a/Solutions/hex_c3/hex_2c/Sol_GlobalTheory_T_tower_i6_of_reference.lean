-- Prove2me | solution 1 for GlobalTheory.T.tower_i6_of_reference
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:33:04.663643+00:00
-- url     : https://prove2.me/submissions/1dc19289-ee98-48f6-97b9-9c4aeb13fbd5

import Mathlib
import Definitions.hex_07.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerI6OfReference
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_96.hex_73.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerI6OfReferenceStatement
import Theorems.hex_37.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_Ht_UpperTower_tower_upper


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (T : RootTower Ψ N) (II : IntersectionSystem) (R : T.Comp → RootModel Ψ N), IsIntersectionSystem II → HasRef T R → T.I6 II := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Ht.UpperTower.tower_upper | exact GlobalTheory.CompanionTheory.Ar.Ht.UpperTower.tower_upper | (intros; apply GlobalTheory.CompanionTheory.Ar.Ht.UpperTower.tower_upper <;> assumption)
end _root_.GlobalTheory.T
