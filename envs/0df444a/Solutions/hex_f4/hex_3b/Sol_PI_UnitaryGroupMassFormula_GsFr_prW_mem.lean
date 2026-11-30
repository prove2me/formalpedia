-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.prW_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:43:50.742731+00:00
-- url     : https://prove2.me/submissions/a4308537-5f7c-42c5-962e-71d451c37efc

import Definitions.hex_a9.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfLoc
import Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet
import Theorems.hex_79.hex_ae.Thm_PI_UnitaryGroupMassFormula_GsFr_wbPart_inWb
import Theorems.hex_ef.hex_48.Thm_PI_UnitaryGroupMassFormula_GsFr_Tz_ne
import Theorems.hex_b4.hex_39.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_self_eq
import Theorems.hex_9f.hex_10.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_add_l
import Theorems.hex_b2.hex_25.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_smul_l


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) (v : Fin (2 * r + k + 1) → ℂ) :
    prW k r z v ∈ Wsp k r z := by
  refine ⟨fun i hi => ?_, ?_⟩
  · have h0 : wbPart k r v i = 0 := wbPart_inWb v i hi
    simp only [prW, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, hz.1 i hi, mul_zero, add_zero]
  · simp only [prW]
    rw [hm_add_l, hm_smul_l, Formalism.FourierDecayAlt.P.TwoByOneBlock.herm_self_eq, mul_neg, div_mul_cancel₀ _ (Tz_ne hz),
      add_neg_cancel]
end PI.UnitaryGroupMassFormula.GsFr
