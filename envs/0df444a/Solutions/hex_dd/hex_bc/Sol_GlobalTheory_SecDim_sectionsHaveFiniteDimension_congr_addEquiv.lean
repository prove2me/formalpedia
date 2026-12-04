-- Prove2me | solution 1 for GlobalTheory.SecDim.sectionsHaveFiniteDimension_congr_addEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:36:52.552199+00:00
-- url     : https://prove2.me/submissions/2bd082ee-570d-4f9b-a027-b75dcf81f0d5

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUniqueLbIsoPullEqOfCoheightLeOne
import Definitions.hex_45.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionsHaveFiniteDimensionInvarianceIsomorphism
import Theorems.hex_2c.hex_f0.Thm_GlobalTheory_SecDim_lineBundle_global_sections_functionField_iff
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZV
noncomputable section
open GlobalTheory GlobalTheory.SecDim
variable {K : Type} [Field K] {X Y : Scheme.{0}}
namespace GlobalTheory.SecDim
theorem _root_.solution (p : X ⟶ Sp K) (q : Y ⟶ Sp K) {M : LB X} {N : LB Y} (E : M.Sec ≃+ N.Sec)
    (hE : ∀ (a : K) (s : M.Sec), E (constHom p a • s) = constHom q a • E s) (r : ℕ) :
    SectionsHaveFiniteDimension p M r ↔ SectionsHaveFiniteDimension q N r := by
  let _ : Module K M.Sec := secModule p M
  let _ : Module K N.Sec := secModule q N
  let E' : M.Sec ≃ₗ[K] N.Sec := E.toLinearEquiv fun a s => hE a s
  rw [lineBundle_global_sections_functionField_iff, lineBundle_global_sections_functionField_iff]
  exact ⟨fun ⟨e⟩ => ⟨e.trans E'⟩, fun ⟨e⟩ => ⟨e.trans E'.symm⟩⟩
end GlobalTheory.SecDim
