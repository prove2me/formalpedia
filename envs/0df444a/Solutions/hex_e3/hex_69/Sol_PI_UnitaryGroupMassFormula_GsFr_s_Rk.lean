-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.s_Rk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:32:18.953209+00:00
-- url     : https://prove2.me/submissions/b29d5467-d31a-43e9-8a69-10349693e85a

import Definitions.hex_c4.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_LocBCore
import Definitions.hex_86.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_PhiMulVec
import Theorems.hex_df.hex_a2.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mul
import Theorems.hex_f1.hex_5e.Thm_PI_UnitaryGroupMassFormula_GsFr_sm_iff
import Theorems.hex_48.hex_84.Thm_PI_UnitaryGroupMassFormula_GsFr_sv_iff
import Theorems.hex_d6.hex_91.Thm_PI_UnitaryGroupMassFormula_UsCost_sm_iff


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
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {p : E → Fin (2 * r + k + 1) → ℂ}
    (hp : Sm p s) (q : Fin (2 * r + k + 1) → ℂ) : Sm (fun x => Rk k r (p x) q) s :=
  sm_iff.2 fun i j => by simp only [Rk, vecMulVec_apply]; exact (sv_iff.1 hp i).mul contDiffOn_const
end PI.UnitaryGroupMassFormula.GsFr
