-- Prove2me | solution 1 for GlobalTheory.KZ.UnRoot.fix_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:52:04.168324+00:00
-- url     : https://prove2.me/submissions/42c8f0f6-f6d9-493f-993a-e1ba47b9bd6c

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_4f.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitMulPowOfKummerVanishesOnInertiaCurve
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff
import Definitions.hex_6b.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqOneOfPowEqOne
import Definitions.hex_46.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemModularUnitsOfRootMemKummerAdjoin
import Theorems.hex_d8.hex_5e.Thm_GlobalTheory_KZ_UnRoot_val_eq_one_iff
import Theorems.hex_14.hex_3b.Thm_GlobalTheory_KZ_UnRoot_val_eq_one_of_pow
import Theorems.hex_ea.hex_08.Thm_GlobalTheory_KZ_UnRoot_root_eq_one
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Polynomial
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.UnRoot
namespace GlobalTheory.KZ.UnRoot
theorem _root_.solution {L : Type} [Field L] (B : ValuationSubring L) {m : ℕ} (hm0 : m ≠ 0) (hm : B.valuation (m : L) = 1)
    {y U g : L} (hy : y ^ m = U) (hg : g ≠ 0) (hu : B.valuation (U / g ^ m) = 1) (φ : L →+* L) (hU : φ U = U)
    (hφg : φ g = g) (hφ : ∀ x, B.valuation x ≤ 1 → B.valuation (φ x - x) < 1) : φ y = y := by
  have hz : B.valuation (y / g) = 1 := val_eq_one_of_pow B hm0 (by rw [div_pow, hy]; exact hu)
  have hz0 : y / g ≠ 0 := ((val_eq_one_iff B _).1 hz).1
  have hy0 : y ≠ 0 := fun h => hz0 (by rw [h, zero_div])
  have h1 : (φ y / y) ^ m = 1 := by
    rw [div_pow, ← map_pow, hy, hU, div_self]
    rw [← hy]; exact pow_ne_zero _ hy0
  have h2 := hφ _ hz.le
  have e : φ (y / g) - y / g = (φ y / y - 1) * (y / g) := by
    rw [map_div₀, hφg]; field_simp
  rw [e, map_mul, hz, mul_one] at h2
  have := root_eq_one B hm h1 h2
  exact (div_eq_one_iff_eq hy0).1 this
end GlobalTheory.KZ.UnRoot
