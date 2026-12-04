-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7.prW_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:53:22.583157+00:00
-- url     : https://prove2.me/submissions/b6789575-5868-4a37-bb4d-0028d8259a21

import Definitions.hex_5c.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBLTools
import Definitions.hex_82.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBL
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_b4.hex_39.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_self_eq
import Theorems.hex_7d.hex_1c.Thm_PI_UnitaryGroupMassFormula_GsFr_hH_ct
import Theorems.hex_41.hex_9e.Thm_PI_UnitaryGroupMassFormula_GsFr_herm_X_gen
import Theorems.hex_8f.hex_2a.Thm_PI_UnitaryGroupMassFormula_GsFr_herm_add_X
import Theorems.hex_9f.hex_10.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_add_l
import Theorems.hex_16.hex_fb.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_add_r
import Theorems.hex_b2.hex_25.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_smul_l
import Theorems.hex_76.hex_3b.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_smul_r
import Theorems.hex_01.hex_0c.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_symm
import Theorems.hex_9e.hex_06.Thm_PI_UnitaryGroupMassFormula_GsFr_sub_wbPart_X
import Theorems.hex_79.hex_ae.Thm_PI_UnitaryGroupMassFormula_GsFr_wbPart_inWb
import Theorems.hex_cb.hex_71.Thm_PI_UnitaryGroupMassFormula_GsFr_wb_hi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CRH Formalism.FourierDecayAlt.P.AdmissibleLieWords Formalism.FourierDecayAlt.P.PartialDerivativeAlgebra
open scoped ContDiff Matrix ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7
theorem _root_.solution {z ξ : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) (hX : ∀ a : Fin r, ξ (esI k r a) = 0) :
    herm (Hpk k r) (PI.UnitaryGroupMassFormula.GsFr.prW k r z ξ) (PI.UnitaryGroupMassFormula.GsFr.prW k r z ξ) * herm (Hpk k r) z z =
      herm (Hpk k r) ξ ξ * herm (Hpk k r) z z - herm (Hpk k r) ξ z * star (herm (Hpk k r) ξ z) := by
  obtain ⟨w, hwdef⟩ : ∃ w, w = PI.UnitaryGroupMassFormula.GsFr.wbPart k r ξ := ⟨_, rfl⟩
  have hx : ξ - w ∈ PI.UnitaryGroupMassFormula.GsFr.Xsp k r := hwdef ▸ PI.UnitaryGroupMassFormula.GsFr.sub_wbPart_X hX
  have hw : inWb k r w := hwdef ▸ PI.UnitaryGroupMassFormula.GsFr.wbPart_inWb ξ
  have hξ : ξ = w + (ξ - w) := by abel
  have e1 : herm (Hpk k r) ξ ξ = herm (Hpk k r) w w := by
    conv_lhs => rw [hξ]
    exact PI.UnitaryGroupMassFormula.GsFr.herm_add_X hw hw hx hx
  have e2 : herm (Hpk k r) ξ z = herm (Hpk k r) w z := by
    conv_lhs => rw [hξ]
    rw [PI.UnitaryGroupMassFormula.GsFr.hm_add_l, PI.UnitaryGroupMassFormula.GsFr.herm_X_gen hx (PI.UnitaryGroupMassFormula.GsFr.wb_hi hz.1), add_zero]
  have hzw : herm (Hpk k r) z w = star (herm (Hpk k r) w z) := PI.UnitaryGroupMassFormula.GsFr.hm_symm _ PI.UnitaryGroupMassFormula.GsFr.hH_ct w z
  have hpr : PI.UnitaryGroupMassFormula.GsFr.prW k r z ξ = w + (herm (Hpk k r) w z / (Tz k r z : ℂ)) • z := by
    rw [hwdef]; rfl
  have hzz : herm (Hpk k r) z z = -((Tz k r z : ℝ) : ℂ) := Formalism.FourierDecayAlt.P.TwoByOneBlock.herm_self_eq z
  have hT : ((Tz k r z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hz.2.ne'
  rw [e1, e2, hpr, PI.UnitaryGroupMassFormula.GsFr.hm_add_l, PI.UnitaryGroupMassFormula.GsFr.hm_add_r, PI.UnitaryGroupMassFormula.GsFr.hm_add_r, PI.UnitaryGroupMassFormula.GsFr.hm_smul_r,
    PI.UnitaryGroupMassFormula.GsFr.hm_smul_l, PI.UnitaryGroupMassFormula.GsFr.hm_smul_l, PI.UnitaryGroupMassFormula.GsFr.hm_smul_r, hzw, hzz, star_div₀]
  have hs : star ((Tz k r z : ℝ) : ℂ) = ((Tz k r z : ℝ) : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
  rw [hs]
  field_simp
  ring
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7
