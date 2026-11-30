-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieTw.exists_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:52:18.83039+00:00
-- url     : https://prove2.me/submissions/9f2dafb0-5a06-45fc-a0ba-a462dc2b7907

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_d3.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackCorrespondence
import Definitions.hex_0a.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackMap
import Definitions.hex_72.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistedHodgeCptCompare

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieTw
variable {S : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R'] {G : Over S} [GrpObj G]
namespace GlobalTheory.CompanionTheory.Ar.LieTw
theorem _root_.solution {x : Sp R ⟶ S} {L L' : Type} [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R L']
    (M : LieModel G x L) (M' : LieModel G x L') :
    ∃ θ : L ≃+ L', (∀ (a : R) e, θ (a • e) = a • θ e) ∧ ∀ e, M'.pt (θ e) = M.pt e := by
  choose f hf using fun e => M'.onto (M.pt e) (M.tan e)
  choose g hg using fun e => M.onto (M'.pt e) (M'.tan e)
  refine ⟨{ toFun := f, invFun := g, left_inv := fun e => M.inj (by rw [hg, hf]),
            right_inv := fun e => M'.inj (by rw [hf, hg]),
            map_add' := fun a b => M'.inj (by rw [hf, M'.add, hf, hf, M.add]) }, fun a e => ?_, hf⟩
  show f (a • e) = a • f e
  apply M'.inj
  apply Over.OverMorphism.ext
  rw [hf, M.smul, M'.smul, hf]
end GlobalTheory.CompanionTheory.Ar.LieTw
