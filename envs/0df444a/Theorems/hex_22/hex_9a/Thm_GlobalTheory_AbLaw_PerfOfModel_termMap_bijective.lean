-- Prove2me | Theorems.hex_22.hex_9a.Thm_GlobalTheory_AbLaw_PerfOfModel_termMap_bijective
-- name    : GlobalTheory.AbLaw.PerfOfModel.termMap_bijective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T06:51:02.57045+00:00
-- url     : https://prove2.me/theorems/229aad15-6ced-5268-9b39-015174a208c6
-- title:
--   Perf Of Model: term Map bijective
-- statement:
--   The Perf Of Model construction uses the term Map bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ThreeTermComplexOfProjectiveCechModel.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ThreeTermComplexOfProjectiveCechModel.lean#L37-L41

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

theorem GlobalTheory.AbLaw.PerfOfModel.termMap_bijective [Finite κ] (hM : M.IsLB)
    (H : IsPullback π f' f (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
    (hD : ∀ I : Finset κ, I.Nonempty → IsAffineOpen (⨅ i ∈ I, D i)) (p : ℕ) :
    Function.Bijective (termMap M D H.w p) := by sorry
