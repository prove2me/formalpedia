-- Prove2me | solution 1 for GlobalTheory.CrisSec.comm_of_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:23:59.216095+00:00
-- url     : https://prove2.me/submissions/d13821ac-e838-4704-ac59-7a7c084c8119

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_c4.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisTorsionFreeCompleteFrobeniusProperties
import Definitions.hex_50.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowDvdTiltUniformizerPowAcrisEventually
import Definitions.hex_d9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusSectionAcrisBreuilKisin
import Theorems.hex_9a.hex_45.Thm_GlobalTheory_CrisSec_pow_canc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.CrisSec
variable {R : Type} [CommRing R] {d : ℕ}
theorem solution {l : ℕ} (hl : ∀ x : R, (l : R) * x = 0 → x = 0) (m : ℕ) {x y : Matrix (Fin d) (Fin d) R}
    (h : x * y = (l : R) ^ m • 1) : y * x = (l : R) ^ m • 1 := by
  have hdet : ∀ z : R, x.det * z = 0 → z = 0 := fun z hz => by
    have h1 := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← pow_mul] at h1
    apply pow_canc hl (m * d)
    rw [← h1, mul_comm x.det, mul_assoc, hz, mul_zero]
  have h0 : x * (y * x - (l : R) ^ m • 1) = 0 := by
    rw [mul_sub, ← Matrix.mul_assoc, h, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, sub_self]
  have h2 : x.det • (y * x - (l : R) ^ m • 1) = 0 := by
    rw [← Matrix.one_mul (y * x - _), ← smul_mul_assoc, ← Matrix.adjugate_mul, Matrix.mul_assoc, h0,
      Matrix.mul_zero]
  rw [← sub_eq_zero]; ext i j
  have := congrFun (congrFun h2 i) j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this ⊢
  exact hdet _ this
