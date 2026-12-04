-- Prove2me | solution 1 for GlobalTheory.Cartier.unitAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:34:12.308749+00:00
-- url     : https://prove2.me/submissions/099ba27a-ab7f-4317-aa60-40ce34a33a7a

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RingKrullDimOfEtaleMvPolynomial
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.CechPic
open GlobalTheory GlobalTheory.Cartier
variable {X : Scheme.{0}} [IsIntegral X]
variable {x : X} {f g : X.functionField}
namespace GlobalTheory.Cartier
theorem _root_.solution (hf : f ≠ 0) : UnitAt x f ↔ RegAt x f ∧ RegAt x f⁻¹ := by
  refine ⟨fun h => ⟨h.regAt, h.inv.regAt⟩, ?_⟩
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have hab : a * b = 1 := algebraMap_stalk_functionField_injective x (by rw [map_mul, map_one, ha, hb, mul_inv_cancel₀ hf])
  exact ⟨a, ⟨⟨a, b, hab, by rw [mul_comm, hab]⟩, rfl⟩, ha⟩
end GlobalTheory.Cartier
