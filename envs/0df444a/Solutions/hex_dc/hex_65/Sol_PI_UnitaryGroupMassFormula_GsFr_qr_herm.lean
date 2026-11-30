-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.qr_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:56:46.234767+00:00
-- url     : https://prove2.me/submissions/cf3c9a1f-c10f-4979-800b-8b0b748d002f

import Definitions.hex_a9.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfLoc
import Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet
import Theorems.hex_02.hex_6a.Thm_PI_UnitaryGroupMassFormula_GsFr_qr_mulVec
import Theorems.hex_b2.hex_25.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_smul_l
import Theorems.hex_76.hex_3b.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_smul_r
import Theorems.hex_28.hex_1f.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_sub_l
import Theorems.hex_32.hex_cc.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_sub_r
import Theorems.hex_01.hex_0c.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_symm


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
variable {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution (hH : Hᴴ = H) (u : Fin m → ℂ) {c : ℂ} (hc0 : c ≠ 0) (hc : c + star c = herm H u u)
    (x y : Fin m → ℂ) : herm H (qr H u c *ᵥ x) (qr H u c *ᵥ y) = herm H x y := by
  rw [qr_mulVec, qr_mulVec]
  simp only [hm_sub_l, hm_sub_r, hm_smul_l, hm_smul_r]
  rw [hm_symm H hH y u, ← hc, star_div₀]
  have hc1 : star c ≠ 0 := star_ne_zero.2 hc0
  field_simp
  ring
end PI.UnitaryGroupMassFormula.GsFr
