-- Prove2me | solution 1 for GlobalTheory.JR.UnitChar.refl_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:02:53.013508+00:00
-- url     : https://prove2.me/submissions/7eb852c0-fb8c-40e4-a31f-28aa6e12cb5b

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjTransposeVecMulVecSelf
import Definitions.hex_81.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCompactIntMatrix
import Definitions.hex_69.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryGroupPositiveCharacterTrivialAndUnimodula
import Theorems.hex_46.hex_6b.Thm_GlobalTheory_UnitWitt_vecMulVec_mulVec_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.UnitChar
variable {r : ℕ} {E : Type} [NontriviallyNormedField E] [StarRing E]
namespace GlobalTheory.JR.UnitChar
theorem _root_.solution (w : Fin r → E) (a : E) (ha : a ≠ 0) (hN : star w ⬝ᵥ w = a + star a) (u : Fin r → E) :
    ((refl w a ha hN : unitaryGroup (Fin r) E) : Matrix (Fin r) (Fin r) E) *ᵥ u = u - (a⁻¹ * (star w ⬝ᵥ u)) • w := by
  show (1 - a⁻¹ • vecMulVec w (star w)) *ᵥ u = _
  have h1 : (a⁻¹ • vecMulVec w (star w)) *ᵥ u = a⁻¹ • (vecMulVec w (star w) *ᵥ u) := by
    ext i; simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [sub_mulVec, one_mulVec, h1, GlobalTheory.UnitWitt.vecMulVec_mulVec_eq, smul_smul]
end GlobalTheory.JR.UnitChar
