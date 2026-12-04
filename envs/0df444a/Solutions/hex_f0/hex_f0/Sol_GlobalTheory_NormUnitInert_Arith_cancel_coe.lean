-- Prove2me | solution 1 for GlobalTheory.NormUnitInert.Arith.cancel_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:27:44.044951+00:00
-- url     : https://prove2.me/submissions/3a4f66a0-d7dd-460c-88a8-784d02363f31

import Mathlib
import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SameOffRefl
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_22.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormProdCmEmbeddingsEqOneOfInert
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsLocalization
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.NormUnitInert GlobalTheory.NormUnitInert.Arith
variable {K : Type*} [Field K] [NumberField K]
namespace GlobalTheory.NormUnitInert.Arith
theorem _root_.solution {P : Ideal (𝓞 K)} (hP : P ≠ ⊥) {A B : Submodule (𝓞 K) K}
    (h : coeSubmodule K P * A = coeSubmodule K P * B) : A = B := by
  have hP0 : (P : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr hP
  have hinv : ((((P : FractionalIdeal (𝓞 K)⁰ K)⁻¹ : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)) *
      coeSubmodule K P = 1 := by
    rw [← FractionalIdeal.coe_coeIdeal, ← FractionalIdeal.coe_mul, inv_mul_cancel₀ hP0, FractionalIdeal.coe_one]
  calc A = 1 * A := (one_mul A).symm
    _ = _ * (coeSubmodule K P * A) := by rw [← hinv, mul_assoc]
    _ = _ * (coeSubmodule K P * B) := by rw [h]
    _ = B := by rw [← mul_assoc, hinv, one_mul]
end GlobalTheory.NormUnitInert.Arith
