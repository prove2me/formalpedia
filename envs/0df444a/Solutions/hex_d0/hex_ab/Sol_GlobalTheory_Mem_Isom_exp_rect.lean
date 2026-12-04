-- Prove2me | solution 1 for GlobalTheory.Mem.Isom.exp_rect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:20:34.026401+00:00
-- url     : https://prove2.me/submissions/acae3c6f-4a26-40a4-acba-8ce22246333b

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
import Theorems.hex_44.hex_69.Thm_GlobalTheory_Mem_RealTranslate_exp_conj_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Isom
open Formalism.UG (cT cT_mul cT_one)
variable {D : D7}
namespace GlobalTheory.Mem.Isom
theorem _root_.solution {m n : ℕ} (hmn : n = m) {a : Matrix (Fin m) (Fin n) ℂ} {b : Matrix (Fin n) (Fin m) ℂ} (hab : a * b = 1)
    (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : a * NormedSpace.exp (t • X) * b = NormedSpace.exp (t • (a * X * b)) := by
  subst hmn
  have hba : b * a = 1 := mul_eq_one_comm.1 hab
  rw [Matrix.mul_assoc, GlobalTheory.Mem.RealTranslate.exp_conj_eq hba X t, ← Matrix.mul_assoc, hab, Matrix.one_mul]
end GlobalTheory.Mem.Isom
