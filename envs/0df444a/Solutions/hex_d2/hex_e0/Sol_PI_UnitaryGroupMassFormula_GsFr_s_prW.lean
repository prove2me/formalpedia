-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.s_prW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:46:38.476861+00:00
-- url     : https://prove2.me/submissions/1503977d-65ae-4e06-a29b-7a21ea4099aa

import Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet
import Definitions.hex_9b.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_SMulVec
import Theorems.hex_3c.hex_1a.Thm_PI_UnitaryGroupMassFormula_GsFr_s_herm
import Theorems.hex_d5.hex_91.Thm_PI_UnitaryGroupMassFormula_GsFr_s_smul
import Theorems.hex_b1.hex_6b.Thm_PI_UnitaryGroupMassFormula_GsFr_s_wbPart
import Theorems.hex_e8.hex_6a.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_add
import Theorems.hex_e0.hex_d0.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_add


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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) {v : E → Fin (2 * r + k + 1) → ℂ} (hv : Sm v s) :
    Sm (fun x => prW k r z (v x)) s := by
  simp only [prW]
  exact (s_wbPart hv).add (s_smul ((s_herm _ (s_wbPart hv) contDiffOn_const).div_const _) contDiffOn_const)
end PI.UnitaryGroupMassFormula.GsFr
