-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.NBk.cm_skew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:43.487197+00:00
-- url     : https://prove2.me/submissions/e10e3c75-4a06-4313-bdb7-812a491149fa

import Definitions.hex_20.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundVDefs
import Definitions.hex_99.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundV
import Theorems.hex_14.hex_e0.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_X_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm
open PI.UnitaryGroupMassFormula.DLm.NBk
variable {k r : ℕ}
variable (Bm : Matrix (Fin r) (Fin (k + 1)) ℂ) (S : Matrix (Fin r) (Fin r) ℂ)
namespace PI.UnitaryGroupMassFormula.DLm.NBk
theorem _root_.solution (hS : Sᴴ = -S) (a b : Fin r) :
    cmOf k r Bm S a b + star (cmOf k r Bm S b a) + (Bm * Matrix.diagonal (hW k) * Bmᴴ) a b = 0 := by
  have h1 : star (S b a) = -S a b := by
    have h := congrFun (congrFun hS a) b
    rw [Matrix.conjTranspose_apply, Matrix.neg_apply] at h
    exact h
  have h2 := X_herm (k := k) Bm a b
  have h3 : star (1 / 2 : ℂ) = 1 / 2 := by simp
  simp only [cmOf, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, star_sub, star_mul', h1, h2, h3]
  ring
end PI.UnitaryGroupMassFormula.DLm.NBk
