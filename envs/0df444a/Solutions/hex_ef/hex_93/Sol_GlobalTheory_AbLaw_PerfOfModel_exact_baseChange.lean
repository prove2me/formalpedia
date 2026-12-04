-- Prove2me | solution 1 for GlobalTheory.AbLaw.PerfOfModel.exact_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:47:56.054331+00:00
-- url     : https://prove2.me/submissions/18bb4be5-49e2-4fcd-aa18-d6142cf9f678

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_df.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CechHOneVanishesOnOpenOfIsAffineOpen
import Definitions.hex_9c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_BijOnKerAndExactOfQuasiIsoBaseChange
import Definitions.hex_97.hex_80.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsMatricesOfProjectiveComplex
import Definitions.hex_a4.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactCechOneOfH1Zero
import Definitions.hex_f8.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ThreeTermComplexOfProjectiveCechModel
import Theorems.hex_92.hex_fa.Thm_GlobalTheory_AbLaw_PerfOfModel_d_termMap
import Theorems.hex_22.hex_9a.Thm_GlobalTheory_AbLaw_PerfOfModel_termMap_bijective
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.AbLaw.PerfOfModel
variable {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] {Y Y' : Scheme.{0}}
  {f : Y ⟶ Spec (CommRingCat.of R)} {f' : Y' ⟶ Spec (CommRingCat.of R')} {π : Y' ⟶ Y}
  (M : LB Y) {κ : Type} [LinearOrder κ] (D : κ → Y.Opens)
variable {M D}
namespace GlobalTheory.AbLaw.PerfOfModel
theorem _root_.solution [Finite κ] (hM : M.IsLB)
    (H : IsPullback π f' f (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
    (hD : ∀ I : Finset κ, I.Nonempty → IsAffineOpen (⨅ i ∈ I, D i))
    (h : Function.Exact ((cechLB f' (M.pull π) fun i => π ⁻¹ᵁ D i).d 0 1).hom
      ((cechLB f' (M.pull π) fun i => π ⁻¹ᵁ D i).d 1 2).hom) :
    Function.Exact (((cechLB f M D).d 0 1).hom.baseChange R')
      (((cechLB f M D).d 1 2).hom.baseChange R') := by
  intro x
  have e₁ := d_termMap M D H.w 1 x
  refine (map_eq_zero_iff _ (termMap_bijective hM H hD 2).1).symm.trans
    (e₁.congr_left.symm.trans ((h _).trans ⟨?_, ?_⟩))
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := (termMap_bijective hM H hD 0).2 y
    exact ⟨z, (termMap_bijective hM H hD 1).1 ((d_termMap M D H.w 0 z).symm.trans hy)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, d_termMap M D H.w 0 z⟩
end GlobalTheory.AbLaw.PerfOfModel
