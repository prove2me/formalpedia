-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TopGood.tower_intersection_of_ample_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:44:01.029864+00:00
-- url     : https://prove2.me/submissions/fcaa18d4-61f3-4b58-84c3-390509473ba5

import Mathlib
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_2e.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatUnitOfSplitRootLinesStatement
import Definitions.hex_d4.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HasReferenceOfSandwichAllPrimesStatement
import Definitions.hex_04.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootModelFlagHeightStatement
import Definitions.hex_f1.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerI5OfFibreInputStatement
import Definitions.hex_96.hex_73.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerI6OfReferenceStatement
import Definitions.hex_38.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerIntersectionOfSandwichSplit
import Theorems.hex_58.hex_cb.Thm_GlobalTheory_T_tower_i5_of_fibre_input


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TopGood
namespace GlobalTheory.CompanionTheory.Ar.TopGood
theorem _root_.solution (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (T : Top.RootTower Ψ (p + q)) (II : IntersectionSystem) (R : T.Comp → Top.RootModel Ψ (p + q))
    (hII : IsIntersectionSystem II) (hR : Ht.HasRef T R)
    (h : ∀ a, Ht.AmpleQ (R a).y (R a).A.a ∧ Ht.FlatUnit (R a) ∧ Ht.FibreInput (j := p) (k := q) (R a)) :
    T.I5 II := by
  obtain ⟨j, rfl⟩ : ∃ j, p = j + 1 := ⟨p - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  exact GlobalTheory.T.tower_i5_of_fibre_input Ψ j k T II R hII hR h
end GlobalTheory.CompanionTheory.Ar.TopGood
