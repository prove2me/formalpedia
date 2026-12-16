-- Prove2me | solution 2 for GlobalTheory.TorRef.ChartHFun.dvd_of_map_dvd
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T17:45:40.677967+00:00
-- url     : https://prove2.me/submissions/5a867d2c-600c-49fa-ac4c-ddb575fb416f

import Mathlib
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Definitions.hex_d7.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelFormAlongDvr
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_1c.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCdvrMkLeContinuum
import Definitions.hex_12.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_RegKrull
import Definitions.hex_87.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalizationAtPrimeIsDiscreteValuationRingOfHeig
import Definitions.hex_45.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeLinearFormPositivity
import Theorems.hex_c3.hex_db.Thm_GlobalTheory_AssocDescent_dvd_of_map_dvd
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
open GlobalTheory GlobalTheory.TorRef GlobalTheory.TorRef.ChartHFun
theorem _root_.solution {A B : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CommRing B] [IsDomain B]
    (i : A →+* B) (hi : Function.Injective i) [IsLocalHom i] {a b : A} (h : i b ∣ i a) : b ∣ a := by
  rcases ValuationRing.dvd_total a b with hab | hba
  · obtain ⟨c, rfl⟩ := hab
    by_cases ha : a = 0
    · subst ha; simp
    · obtain ⟨d, hd⟩ := h
      have hia : i a ≠ 0 := fun h0 => ha (hi (by rw [h0, map_zero]))
      rw [map_mul, mul_assoc] at hd
      have h1 : i c * d = 1 := mul_left_cancel₀ hia (by rw [mul_one]; exact hd.symm)
      have hc : IsUnit c := isUnit_of_map_unit i c (isUnit_iff_exists_inv.mpr ⟨d, h1⟩)
      exact hc.mul_right_dvd.mpr dvd_rfl
  · exact hba
