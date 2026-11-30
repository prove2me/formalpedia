-- Prove2me | Theorems.hex_27.hex_75.Thm_PositivityTheory_UnitarySelfGeneration_Isomove_htAt_push
-- name    : PositivityTheory.UnitarySelfGeneration.Isomove.htAt_push
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:55:53.749509+00:00
-- url     : https://prove2.me/theorems/27750664-08bc-5ae4-bdd1-b93c40fcd1ae
-- title:
--   Isomove: ht At push
-- statement:
--   The Isomove construction uses the ht At push property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/LieModelTransportIsomorphism.lean#L59-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/LieModelTransportIsomorphism.lean#L59-L121

import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_a8.hex_23.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_MvSecValComp
import Definitions.hex_52.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeilPairingPullbackIffStatement
import Definitions.hex_b9.hex_83.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LieModelTransportIsomorphism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open PositivityTheory PositivityTheory.UnitarySelfGeneration
open PositivityTheory.UnitarySelfGeneration.Isomove
open PositivityTheory.UnitarySelfGeneration.Isomove
variable {X X' : Scheme.{0}} {G : Over X} {G' : Over X'} [GrpObj G] [GrpObj G'] {f : X' ⟶ X} {φ : G'.left ⟶ G.left}
  {g : X ⟶ X'} {ψ : G.left ⟶ G'.left} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {ξ' : Sp Ω ⟶ X'}
  {V : Type} [AddCommGroup V] [Module Ω V]

theorem PositivityTheory.UnitarySelfGeneration.Isomove.htAt_push (hψ : IsGrpPullback G G' g ψ) (fg : f ≫ g = 𝟙 _) (gf : g ≫ f = 𝟙 _)
    (φψ : φ ≫ ψ = 𝟙 _) (ψφ : ψ ≫ φ = 𝟙 _) (hξ : ξ' ≫ f = ξ)
    {M : LieModel G ξ V} {M' : LieModel G' ξ' V} (hM : ∀ e, (M.pt e).left ≫ ψ = (M'.pt e).left)
    {L : LB G.left} {L' : LB G'.left} {n : ℕ}
    (hW : ∀ (k : Type) [Field k] (z' : Sp k ⟶ X') (z : Sp k ⟶ X), z' ≫ f = z →
      ∀ (a' b' : Over.mk z' ⟶ G') (a b : Over.mk z ⟶ G) (c : kˣ), a'.left ≫ φ = a.left → b'.left ≫ φ = b.left →
      Out.WeilIs G L n a b (unitOn c) → Out.WeilIs G' L' n a' b' (unitOn c))
    (q' : Cpt ξ') (q : Cpt ξ) (hq : f q'.1 = q.1) (x' : Over.mk ξ' ⟶ G') (x : Over.mk ξ ⟶ G)
    (hx : x'.left ≫ φ = x.left) (w : Module.Dual Ω V) (hw : M'.IsHTAt L' n x' q' w) : M.IsHTAt L n x q w := by sorry
