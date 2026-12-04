-- Prove2me | solution 1 for GlobalTheory.TwistIsTranslate.twist_iso_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:22:55.558834+00:00
-- url     : https://prove2.me/submissions/afa9cc80-2fda-41ac-89f9-304a7affbb33

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4a.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionDivision
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_d5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsRigidifiedTwist
import Definitions.hex_65.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPolarisationFormOfLineBundleStatement
import Definitions.hex_8b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteAndSurjectiveOfFormIsStatement
import Definitions.hex_68.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TwistAmpleBundleTranslationBundleIsoTranslate
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_TwistIsTranslate_exists_comp_eq
import Theorems.hex_c1.hex_7c.Thm_GlobalTheory_TwistIsTranslate_iso_of_formIs
import Theorems.hex_0c.hex_31.Thm_GlobalTheory_T_exists_polarisationForm_of_lineBundle
import Theorems.hex_85.hex_97.Thm_P2M_GlobalTheory_T_isFinite_and_surjective_of_formIs__b213c25ad726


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZV
open GlobalTheory GlobalTheory.TwistIsTranslate
open CechPic
variable {K : Type} [Field K]
namespace GlobalTheory.TwistIsTranslate
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (K : Type) [Field K] [IsAlgClosed K] (P : Out.PolAV (Sp K)) (M : LB P.A.left) (y : 𝟙_ (Over (Sp K)) ⟶ P.A), M.IsLB → Out.RelAmple P.A M → ∃ x : 𝟙_ (Over (Sp K)) ⟶ P.A, LBIso (LB.div M (LB.LinComb P.L (K := Fin 2) ![𝟙 P.A.left, ((toUnit P.A ≫ y) * 𝟙 P.A).left] ![1, -1])) (M.pull ((toUnit P.A ≫ x) * 𝟙 P.A).left) := by
  intro hA hB K _ _ P M y hM hAmp
  obtain ⟨s, hs⟩ := GlobalTheory.T.exists_polarisationForm_of_lineBundle hA hB K P M hM
  obtain ⟨hfin, hsurj⟩ := GlobalTheory.T.isFinite_and_surjective_of_formIs' hA hB K P M s hM hAmp hs
  obtain ⟨x, hx⟩ := exists_comp_eq s y
  refine ⟨x, ?_⟩
  have h := iso_of_formIs P M hM s hs x
  rwa [hx] at h
end GlobalTheory.TwistIsTranslate
