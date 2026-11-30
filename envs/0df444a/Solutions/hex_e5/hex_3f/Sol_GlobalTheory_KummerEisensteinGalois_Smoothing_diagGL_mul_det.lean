-- Prove2me | solution 1 for GlobalTheory.KummerEisensteinGalois.Smoothing.diagGL_mul_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:03:07.723846+00:00
-- url     : https://prove2.me/submissions/9ae312e5-64e4-423f-9f0b-5dcd51d80bf7

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_c8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PieceUnitSetEqSmoothingMulPieceRaw
import Theorems.hex_c2.hex_47.Thm_GlobalTheory_KummerEisensteinGalois_Smoothing_diagGL_mul_zero
import Theorems.hex_e1.hex_5b.Thm_GlobalTheory_KummerEisensteinGalois_Smoothing_diagGL_mul_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
open GlobalTheory GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.Smoothing
variable {K : Type*} [Field K] [CharZero K]
namespace GlobalTheory.KummerEisensteinGalois.Smoothing
theorem _root_.solution {R : Type*} [CommRing R] (u v : Rˣ) (γ : GL (Fin 2) R) :
    ((diagGL u v * γ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).det =
      (u : R) * v * (γ : Matrix (Fin 2) (Fin 2) R).det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [diagGL_mul_zero, diagGL_mul_one]
  ring
end GlobalTheory.KummerEisensteinGalois.Smoothing
