-- Prove2me | solution 1 for GlobalTheory.PartsCompare.dualPoly_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:48:32.57873+00:00
-- url     : https://prove2.me/submissions/b7720da7-9ba8-4576-a10f-0b575c2e90dd

import Mathlib
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_33.hex_a8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisedDualSystem
import Definitions.hex_94.hex_6c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BaseSetLabels
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_03.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitDetOfSplitDetermines
import Theorems.hex_39.hex_e9.Thm_Formalism_L2_DIV_coeff_dualPoly_of_le
import Theorems.hex_88.hex_18.Thm_Formalism_L2_DIV_coeff_dualPoly_of_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev IsDedekindDomain NumberField Polynomial
open scoped Pointwise
open GlobalTheory GlobalTheory.PartsCompare
open GlobalTheory.IndefiniteRowSideFullHecke
variable {K L : Type} [Field K] [Field L]
namespace GlobalTheory.PartsCompare
theorem _root_.solution {a : K} (ha : a ≠ 0) (s : K) (p : K[X]) :
    dualPoly s (p.comp (C a⁻¹ * X)) = dualPoly (s * a) p := by
  have hd : (p.comp (C a⁻¹ * X)).natDegree = p.natDegree := by
    rw [natDegree_comp, natDegree_C_mul_X _ (inv_ne_zero ha), mul_one]
  have hl : (p.comp (C a⁻¹ * X)).leadingCoeff = p.leadingCoeff * a⁻¹ ^ p.natDegree := by
    rw [leadingCoeff, hd, comp_C_mul_X_coeff, leadingCoeff]
  ext i
  by_cases hi : i ≤ p.natDegree
  · rw [coeff_dualPoly_of_le _ _ (hd ▸ hi), coeff_dualPoly_of_le _ _ hi, hl, hd, comp_C_mul_X_coeff]
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
    rw [hj, Nat.add_sub_cancel_left, pow_add, mul_pow]
    have h1 : a⁻¹ ^ i * a ^ i = 1 := by rw [← mul_pow, inv_mul_cancel₀ ha, one_pow]
    have h2 : a⁻¹ ^ j ≠ 0 := pow_ne_zero _ (inv_ne_zero ha)
    have h3 : (a⁻¹ ^ i)⁻¹ = a ^ i := by rw [inv_pow, inv_inv]
    rw [mul_inv, mul_inv, h3]
    field_simp
  · have hi' := not_le.1 hi
    rw [coeff_dualPoly_of_lt _ _ (hd ▸ hi'), coeff_dualPoly_of_lt _ _ hi']
end GlobalTheory.PartsCompare
