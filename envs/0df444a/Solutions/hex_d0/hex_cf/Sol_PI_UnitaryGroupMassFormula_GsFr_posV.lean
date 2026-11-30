-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.posV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:01:05.855+00:00
-- url     : https://prove2.me/submissions/390a1bba-e6d2-4bc4-91e1-4127b08c1bb1

import Definitions.hex_68.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_IsotropicSubspaceEqPrimed
import Definitions.hex_a9.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HmSelfRe
import Theorems.hex_4c.hex_ea.Thm_PI_UnitaryGroupMassFormula_GsFr_pos_b
import Theorems.hex_90.hex_af.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_jV
import Theorems.hex_77.hex_43.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_jV_wbPart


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
theorem _root_.solution {z u : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) (hu : inWb k r u)
    (huz : herm (Hpk k r) u z = 0) (hu0 : u ≠ 0) : 0 < (herm (Hpk k r) u u).re := by
  have eu := Formalism.FourierDecayAlt.P.TwoByOneBlock.jV_wbPart hu
  have ez := Formalism.FourierDecayAlt.P.TwoByOneBlock.jV_wbPart hz.1
  rw [← eu, ← ez, Formalism.FourierDecayAlt.P.TwoByOneBlock.herm_jV] at huz
  rw [← eu, Formalism.FourierDecayAlt.P.TwoByOneBlock.herm_jV]
  refine pos_b ?_ huz ?_
  · have h2 := hz.2
    unfold Tz at h2
    rw [← ez, Formalism.FourierDecayAlt.P.TwoByOneBlock.herm_jV] at h2
    linarith
  · intro h
    apply hu0
    rw [← eu, h]
    funext i
    simp [Formalism.FourierDecayAlt.P.TwoByOneBlock.jV]
end PI.UnitaryGroupMassFormula.GsFr
