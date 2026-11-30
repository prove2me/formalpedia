-- Prove2me | solution 1 for GlobalTheory.SecTwist.finrank_of_isSecBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:16:16.416076+00:00
-- url     : https://prove2.me/submissions/85617f2c-1ecc-4b47-b78f-7613758fe3a0

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_09.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FinrankOfIsSecBasis
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.SecTwist
variable {X X' Y Z : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
namespace GlobalTheory.SecTwist
theorem _root_.solution {S : Scheme.{0}} (A : Over S) [GrpObj A] (L : LB A.left) (a : ℤ) (T : Over S)
    [Nontrivial Γ(T.left, ⊤)] {n : ℕ} (b : Fin n → LB.Sec (LPow A L a T)) (hb : IsSecBasis _ b) :
    Module.finrank Γ(T.left, ⊤) (SecM A L a T) = n := by
  let F := Fintype.linearCombination Γ(T.left, ⊤) (fun i => (SecM.ofSec A (b i) : SecM A L a T))
  have hF : ∀ r j, (F r).1 j = ∑ i, ((T ⊗ A).left.presheaf.map (homOfLE le_top).op).hom
      ((fst T A).left.appTop.hom (r i)) * (b i).f j := fun r j => by
    simp only [F, Fintype.linearCombination_apply, Submodule.coe_sum, Finset.sum_apply]
    rfl
  have bij : Function.Bijective F := by
    refine (Function.bijective_iff_existsUnique F).2 fun s => ?_
    obtain ⟨r, hr, hu⟩ := hb (SecM.toSec A s)
    refine ⟨r, Subtype.ext (funext fun j => (hF r j).trans (hr j).symm), fun r' hr' => hu r' fun j => ?_⟩
    exact (congrArg (fun t => t.1 j) hr').symm.trans (hF r' j)
  rw [← (LinearEquiv.ofBijective F bij).finrank_eq, Module.finrank_fin_fun]
end GlobalTheory.SecTwist
