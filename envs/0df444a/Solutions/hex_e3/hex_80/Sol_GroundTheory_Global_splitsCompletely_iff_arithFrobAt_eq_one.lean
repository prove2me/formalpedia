-- Prove2me | solution 1 for GroundTheory.Global.splitsCompletely_iff_arithFrobAt_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:54:15.999806+00:00
-- url     : https://prove2.me/submissions/d5b3b0e9-7349-4610-8944-f3352d33d48f

import Mathlib
import Definitions.hex_02.hex_6d.Def_GroundTheory_GlobalFields_GlobalReciprocity_Frobenius
import Definitions.hex_8b.hex_f5.Def_GroundTheory_GlobalFields_GlobalReciprocity_LocalSurjective
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_3a.hex_2f.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassFieldLocal
import Theorems.hex_bd.hex_46.Thm_GroundTheory_Global_exists_ord_eq_one_units
import Theorems.hex_ca.hex_c1.Thm_GroundTheory_Global_ord_zpow_units
import Theorems.hex_52.hex_56.Thm_GroundTheory_Global_ramificationIdx_eq_one_of_units_le_ker_localSymbol
import Theorems.hex_71.hex_09.Thm_GroundTheory_Global_splitsCompletely_iff_localSymbol_eq_one
import Theorems.hex_ed.hex_84.Thm_GroundTheory_Global_localSymbol_eq_arithFrobAt
import Theorems.hex_e8.hex_b4.Thm_GroundTheory_LocalField_ord_eq_zero_iff_mem
import Theorems.hex_6c.hex_2f.Thm_GroundTheory_LocalField_ord_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField ValuativeRel GroundTheory.LocalField SemiLocal WithZero
open scoped Pointwise
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)] (v : HeightOneSpectrum (𝓞 K))
namespace GroundTheory.Global
theorem _root_.solution
    (h : unitFiltrationUnits (v.adicCompletion K) 0 ≤ (localSymbol L v).ker)
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] :
    SplitsCompletely L v ↔ arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal = 1 := by
  have he := ramificationIdx_eq_one_of_units_le_ker_localSymbol v h w
  obtain ⟨π, hπ⟩ := exists_ord_eq_one_units (v.adicCompletion K)
  have hF := localSymbol_eq_arithFrobAt v w he hπ
  rw [splitsCompletely_iff_localSymbol_eq_one]
  constructor
  · intro h1
    rw [← hF]
    exact h1 π
  · intro h1 x
    have hu : (π ^ ord (x : v.adicCompletion K))⁻¹ * x ∈ unitFiltrationUnits (v.adicCompletion K) 0 := by
      rw [← ord_eq_zero_iff_mem, Units.val_mul, ord_mul (Units.ne_zero _) (Units.ne_zero _),
        ← zpow_neg, ord_zpow_units hπ]
      ring
    have hx : x = π ^ ord (x : v.adicCompletion K) * ((π ^ ord (x : v.adicCompletion K))⁻¹ * x) := by
      rw [mul_inv_cancel_left]
    rw [hx, map_mul, h hu, mul_one, map_zpow, hF, h1, one_zpow]
end GroundTheory.Global
