-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.NBk.nbm_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:42:09.456138+00:00
-- url     : https://prove2.me/submissions/95005772-d17a-460c-bee4-730689c1843a

import Definitions.hex_99.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundV
import Definitions.hex_d7.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundW
import Theorems.hex_f8.hex_56.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_mul_diagonal_conjTranspose_apply
import Theorems.hex_97.hex_76.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nbm_cm
import Theorems.hex_30.hex_53.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_cases3
import Theorems.hex_c3.hex_cc.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_ee
import Theorems.hex_a0.hex_08.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_es
import Theorems.hex_01.hex_ca.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_ew
import Theorems.hex_aa.hex_8f.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_se
import Theorems.hex_0d.hex_c0.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_ss
import Theorems.hex_a0.hex_65.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_sw
import Theorems.hex_c3.hex_43.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_we
import Theorems.hex_8e.hex_30.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_ws
import Theorems.hex_f3.hex_db.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_ww
import Theorems.hex_b9.hex_45.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_sum_split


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
namespace PI.UnitaryGroupMassFormula.DLm.NBk
theorem _root_.solution (Ba B : Matrix (Fin r) (Fin (k + 1)) ℂ) (Sa S : Matrix (Fin r) (Fin r) ℂ) :
    unipotentBlockMatrix k r Ba Sa * unipotentBlockMatrix k r B S =
      unipotentBlockMatrix k r (Ba + B) (Sa + S + (1 / 2 : ℂ) •
        (B * Matrix.diagonal (hW k) * Baᴴ - Ba * Matrix.diagonal (hW k) * Bᴴ)) := by
  ext p q
  rw [Matrix.mul_apply, sum_split]
  induction p using cases3 <;> induction q using cases3 <;>
    simp only [nb_ee, nb_we, nb_se, nb_ew, nb_ww, nb_sw, nb_es, nb_ws, nb_ss, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero, zero_add, ite_mul, mul_ite, one_mul, mul_one, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.add_apply, star_add]
  all_goals first
    | done
    | (rw [nbm_cm, mul_diagonal_conjTranspose_apply, ← Finset.sum_neg_distrib]; ring)
    | ring
end PI.UnitaryGroupMassFormula.DLm.NBk
