-- Prove2me | solution 1 for GlobalTheory.HeckeKerAll.exists_nsmul_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:32:13.450855+00:00
-- url     : https://prove2.me/submissions/272687d5-ef23-4437-b07b-757a3eaaa9a0

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_7d.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_HeckeKerZero
import Definitions.hex_8b.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsNsmulOfDvd
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.HeckeKerAll
open GlobalTheory.HeckeTate GlobalTheory.HeckeKerModel
namespace GlobalTheory.HeckeKerAll
theorem _root_.solution {M : Type} [AddCommGroup M] (B : M →+ M →+ ℤ) (hB : Function.Bijective B) {m : ℕ}
    (hm : m ≠ 0) {x : M} (h1 : ∀ y, (m : ℤ) ∣ B x y) : ∃ z, m • z = x := by
  choose q hq using h1
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm
  have hadd : ∀ y z, q (y + z) = q y + q z := by
    intro y z
    apply mul_left_cancel₀ hm'
    rw [mul_add, ← hq, ← hq, ← hq, map_add]
  obtain ⟨z, hz⟩ := hB.2 (AddMonoidHom.mk' q hadd)
  refine ⟨z, hB.1 ?_⟩
  ext y
  simp [hz, hq]
end GlobalTheory.HeckeKerAll
