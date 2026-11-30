-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBC.limit_average_translate_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:14:43.593135+00:00
-- url     : https://prove2.me/submissions/92e03b82-ccd4-4c4f-a4e7-d3a035717961

import Definitions.hex_a5.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCLim
import Definitions.hex_39.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCSplit
import Theorems.hex_97.hex_ee.Thm_Formalism_FourierDecayAlt_P_PBC_GermData_phiRG_bdd
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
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
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory
open scoped ComplexConjugate ComplexOrder Matrix
noncomputable section
open Classical
variable {H : Type} {f : ℕ}
variable {Y : Finset H} {U P Q : Fin f → H × ℂ → H × ℂ → ℂ} {hat : Fin f → ℂ → H → H → ℂ}
variable (Λ : AddSubgroup (crystallineComparison.V f)) (LIM : (Λ → ℂ) → ℂ)
namespace Formalism.FourierDecayAlt.P.PBC
theorem _root_.solution (hG : GermData Y U P Q hat) (κ : H → H → ℂ) (hL : crystallineComparison.IsMean LIM) {σ σ' : crystallineComparison.V f}
    (hσ' : σ' ∈ Λ) :
    A0 Λ LIM Y κ U P Q (σ - σ') =
      LIM (fun x : Λ => phiRG Y κ U P Q ((x : crystallineComparison.V f) + σ') ((x : crystallineComparison.V f) + σ)) := by
  obtain ⟨CR, hCR⟩ := hG.phiRG_bdd κ
  have hb : crystallineComparison.Bdd (fun x : Λ => phiRG Y κ U P Q (x : crystallineComparison.V f) ((x : crystallineComparison.V f) + (σ - σ'))) :=
    ⟨CR, fun _ => hCR _ _⟩
  have ht := hL.2.2.2.2 _ ⟨σ', hσ'⟩ hb
  simp only [A0]
  rw [← ht]
  congr 1
  funext x
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_mk]
  rw [show (x : crystallineComparison.V f) + σ' + (σ - σ') = (x : crystallineComparison.V f) + σ by abel]
end Formalism.FourierDecayAlt.P.PBC
