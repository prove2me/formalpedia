-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.NBk.nb_ee
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:05:19.687862+00:00
-- url     : https://prove2.me/submissions/d1f5cba6-1cc3-4f45-aa58-9ca0585a82e5

import Definitions.hex_20.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundVDefs
import Definitions.hex_99.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundV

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
theorem _root_.solution (a b : Fin r) : unipotentBlockMatrix k r Bm S (eI k r a) (eI k r b) = if a = b then 1 else 0 := by
  ((simp only [unipotentBlockMatrix, Matrix.of_apply]; split_ifs <;> (try (exfalso; simp only [Fin.ext_iff, eI_val, wI_val, esI_val] at *; omega)) <;> simp [eI_back, wI_back, esI_back]))
end PI.UnitaryGroupMassFormula.DLm.NBk
