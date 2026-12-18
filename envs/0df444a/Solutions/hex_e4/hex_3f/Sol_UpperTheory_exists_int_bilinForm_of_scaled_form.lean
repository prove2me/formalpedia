-- Prove2me | solution 1 for UpperTheory.exists_int_bilinForm_of_scaled_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T22:34:49.643162+00:00
-- url     : https://prove2.me/submissions/9f191a28-7d6a-4198-9b22-ad6aae77c332

import Definitions.hex_50.hex_20.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_WitSys
import Definitions.hex_50.hex_56.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ScaledFormDenEqOneOnLattice
import Definitions.hex_0e.hex_f2.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsIntBilinFormOfScaledForm
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_4f.hex_98.Thm_UpperTheory_scaled_form_den_eq_one_on_lattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.PELU GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo UpperTheory.Gal.W2.Wit
open scoped TensorProduct
namespace UpperTheory
theorem _root_.solution :
    ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (X : UpperTheory.Gal.W2.Wit.Sys D), ∃ E : LinearMap.BilinForm ℤ X.lat, ∀ u w : X.lat, ((E u w : ℤ) : ℚ) = X.s * X.B (u : VQ D) (w : VQ D) := by
  intro p _ D X
  have h : ∀ u w : X.lat, (((X.s * X.B (u : VQ D) (w : VQ D)).num : ℤ) : ℚ)
      = X.s * X.B (u : VQ D) (w : VQ D) := fun u w =>
    Rat.coe_int_num_of_den_eq_one (UpperTheory.scaled_form_den_eq_one_on_lattice p D X u w u.2 w.2)
  refine ⟨LinearMap.mk₂ ℤ (fun u w : X.lat => (X.s * X.B (u : VQ D) (w : VQ D)).num)
    ?_ ?_ ?_ ?_, ?_⟩
  · intro u u' w
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_add, h, h, h, AddSubgroup.coe_add, map_add, LinearMap.add_apply, mul_add]
  · intro c u w
    apply Int.cast_injective (α := ℚ)
    rw [smul_eq_mul, Int.cast_mul, h, h, AddSubgroup.coe_zsmul,
      LinearMap.map_smul_of_tower, LinearMap.smul_apply, zsmul_eq_mul]
    ring
  · intro u w w'
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_add, h, h, h, AddSubgroup.coe_add, map_add, mul_add]
  · intro c u w
    apply Int.cast_injective (α := ℚ)
    rw [smul_eq_mul, Int.cast_mul, h, h, AddSubgroup.coe_zsmul,
      LinearMap.map_smul_of_tower, zsmul_eq_mul]
    ring
  · intro u w
    rw [LinearMap.mk₂_apply]
    exact h u w
end UpperTheory
