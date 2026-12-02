-- Prove2me | solution 1 for PI.ScRefExists.WB.hG_sum_right
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:36:38.900342+00:00
-- url     : https://prove2.me/submissions/ad1f5f0e-fb3e-4a6c-b323-be5cdd34bb99

import Definitions.hex_85.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_HGZeroRight
import Definitions.hex_9a.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_WBasis
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S
open PI.ScRefExists.Sk
open PI PI.ScRefExists PI.ScRefExists.WB
variable (I : Formalism.MainNotions.S.AutInst)
theorem _root_.solution {ι : Type*} (s : Finset ι) (x : Fin I.n → I.E) (y : ι → Fin I.n → I.E) :
    hG I x (∑ t ∈ s, y t) = ∑ t ∈ s, hG I x (y t)  := by
  simp only [PI.ScRefExists.Sk.hG, Formalism.UG.hform, dotProduct, Matrix.vecMul, Finset.sum_apply, map_sum, Finset.mul_sum]
  exact (Finset.sum_congr rfl (fun i _ => Finset.sum_comm)).trans Finset.sum_comm

