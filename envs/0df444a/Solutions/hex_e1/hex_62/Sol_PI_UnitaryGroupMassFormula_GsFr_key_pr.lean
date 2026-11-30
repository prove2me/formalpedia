-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.key_pr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:50:18.728224+00:00
-- url     : https://prove2.me/submissions/bd5c3262-daad-49eb-8da5-900ff7b99a06

import Definitions.hex_a9.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfLoc
import Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet
import Theorems.hex_9e.hex_06.Thm_PI_UnitaryGroupMassFormula_GsFr_sub_wbPart_X
import Theorems.hex_8f.hex_2a.Thm_PI_UnitaryGroupMassFormula_GsFr_herm_add_X
import Theorems.hex_b4.hex_39.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_self_eq
import Theorems.hex_41.hex_9e.Thm_PI_UnitaryGroupMassFormula_GsFr_herm_X_gen
import Theorems.hex_9f.hex_10.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_add_l
import Theorems.hex_b2.hex_25.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_smul_l
import Theorems.hex_76.hex_3b.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_smul_r
import Theorems.hex_cb.hex_71.Thm_PI_UnitaryGroupMassFormula_GsFr_wb_hi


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
theorem _root_.solution {z ξ : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) (hX : ∀ a : Fin r, ξ (esI k r a) = 0)
    (h0 : prW k r z ξ = 0) :
    herm (Hpk k r) ξ ξ * herm (Hpk k r) z z = herm (Hpk k r) ξ z * star (herm (Hpk k r) ξ z) := by
  have h0' := h0
  unfold prW at h0'
  have hw : wbPart k r ξ = (-(herm (Hpk k r) (wbPart k r ξ) z / (Tz k r z : ℂ))) • z := by
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0'
  set c := -(herm (Hpk k r) (wbPart k r ξ) z / (Tz k r z : ℂ))
  have hx := sub_wbPart_X hX
  have hξ : ξ = c • z + (ξ - wbPart k r ξ) := by rw [← hw]; abel
  have hcz : inWb k r (c • z) := fun i hi => by simp [hz.1 i hi]
  have e1 : herm (Hpk k r) ξ ξ = herm (Hpk k r) (c • z) (c • z) := by
    conv_lhs => rw [hξ]
    exact herm_add_X hcz hcz hx hx
  have e2 : herm (Hpk k r) ξ z = herm (Hpk k r) (c • z) z := by
    conv_lhs => rw [hξ]
    rw [hm_add_l, herm_X_gen hx (wb_hi hz.1), add_zero]
  rw [e1, e2]
  simp only [hm_smul_l, hm_smul_r, Formalism.FourierDecayAlt.P.TwoByOneBlock.herm_self_eq, star_mul', star_neg, Complex.star_def,
    Complex.conj_ofReal]
  ring
end PI.UnitaryGroupMassFormula.GsFr
