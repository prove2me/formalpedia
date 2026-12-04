-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.u_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:41:10.553675+00:00
-- url     : https://prove2.me/submissions/af419598-052b-4266-a2f2-39617dc96ccd

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_35.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDecomposition
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
import Theorems.hex_c1.hex_6a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_herm_self_real
import Theorems.hex_b0.hex_6d.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_unitH_eq
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_f9.hex_1a.Thm_Formalism_FourierDecayAlt_P_B2x6_herm_self_real
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_26.hex_2f.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_self_real
import Theorems.hex_3f.hex_90.Thm_PI_PolynomialProperness_GN_mul_inv
import Theorems.hex_b2.hex_25.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_smul_l
import Theorems.hex_76.hex_3b.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_smul_r
import Theorems.hex_28.hex_1f.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_sub_l
import Theorems.hex_d0.hex_cf.Thm_PI_UnitaryGroupMassFormula_GsFr_posV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res



set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Matrix Formalism.REAL Formalism.QuantumDeterminants PI.UnitaryGroupMassFormula.GsFr
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
theorem _root_.solution {z' : Fin (2 * r + k + 1) → ℂ} (hz' : C2.StdZ k r z') {w p : Fin (2 * r + k + 1) → ℂ}
    (hp : p ∈ Wsp k r z') :
    herm (Hpk k r) (w - herm (Hpk k r) w (unitH k r p) • unitH k r p) p = 0 := by
  by_cases hp0 : p = 0
  · subst hp0; simp [herm]
  have hpos := posV hz' hp.1 hp.2 hp0
  set s := (herm (Hpk k r) p p).re with hs
  rw [unitH_eq, hm_sub_l, hm_smul_l, hm_smul_l, hm_smul_r, herm_self_real p, ← hs]
  simp only [Complex.ofReal_re]
  have hss : (Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹ * s = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  have hst : star (((Real.sqrt s)⁻¹ : ℝ) : ℂ) = (((Real.sqrt s)⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
  rw [hst]
  have : ((((Real.sqrt s)⁻¹ : ℝ) : ℂ) * herm (Hpk k r) w p) * ((((Real.sqrt s)⁻¹ : ℝ) : ℂ) * ((s : ℝ) : ℂ)) =
      (((Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹ * s : ℝ) : ℂ) * herm (Hpk k r) w p := by push_cast; ring
  rw [this, hss]
  push_cast
  ring
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
