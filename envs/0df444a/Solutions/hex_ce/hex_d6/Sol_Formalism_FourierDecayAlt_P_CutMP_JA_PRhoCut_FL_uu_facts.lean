-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.FL.uu_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:08:58.294288+00:00
-- url     : https://prove2.me/submissions/efb26a0b-74eb-47ff-8cc6-efe8f5038148

import Definitions.hex_83.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoCut
import Definitions.hex_38.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapNrmW
import Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
import Definitions.hex_cd.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoFrameLoc
import Theorems.hex_b4.hex_78.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_PRhoCut_FL_ehat_facts
import Theorems.hex_ff.hex_8b.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_conj
import Theorems.hex_cc.hex_bf.Thm_Formalism_FourierDecayAlt_P_B2x8_herm_conj
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_a2.hex_a5.Thm_Formalism_FourierDecayAlt_P_Qx8_herm_conj
import Theorems.hex_8e.hex_2a.Thm_P2M_Formalism_FourierDecayAlt_P_Qx8_herm_add_left__13aa38a1a87a
import Theorems.hex_26.hex_ca.Thm_P2M_Formalism_FourierDecayAlt_P_Qx8_herm_add_right__6879cf36a61e
import Theorems.hex_a1.hex_d2.Thm_PI_PolynomialProperness_CoreW_herm_conj
import Theorems.hex_18.hex_42.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_herm_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Filter Topology
open scoped Matrix ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.FL
open Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.FL
theorem _root_.solution {e₀ b : Fin (2 * r + k + 1) → ℂ} (he : herm (Hpk k r) e₀ e₀ = 1) (hN : 0 < (herm (Hpk k r) b b).re)
    (hs : herm (Hpk k r) b e₀ ≠ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ herm (Hpk k r) (uu k r e₀ b) (uu k r e₀ b) = ((2 + 2 * c : ℝ) : ℂ) ∧
      hh k r (uu k r e₀ b) e₀ = -ehat k r e₀ b := by
  obtain ⟨h1, hc, -⟩ := ehat_facts hN hs
  set c : ℝ := ‖herm (Hpk k r) b e₀‖ / Real.sqrt (herm (Hpk k r) b b).re with hcdef
  have hc0 : 0 ≤ c := div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hc' : herm (Hpk k r) e₀ (ehat k r e₀ b) = (c : ℂ) := by
    rw [← Qx8.herm_conj, hc, Complex.star_def, Complex.conj_ofReal]
  have heu : herm (Hpk k r) e₀ (uu k r e₀ b) = ((1 + c : ℝ) : ℂ) := by
    unfold uu; rw [Qx8.herm_add_right', he, hc']; push_cast; ring
  have huu : herm (Hpk k r) (uu k r e₀ b) (uu k r e₀ b) = ((2 + 2 * c : ℝ) : ℂ) := by
    unfold uu
    rw [Qx8.herm_add_left', Qx8.herm_add_right', Qx8.herm_add_right', he, hc', hc, h1]
    push_cast; ring
  refine ⟨c, hc0, huu, ?_⟩
  have h2 : (2 : ℂ) + 2 * (c : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 2 + 2 * c := by linarith
    exact_mod_cast this.ne'
  have hco : 2 * herm (Hpk k r) e₀ (uu k r e₀ b) / herm (Hpk k r) (uu k r e₀ b) (uu k r e₀ b) = 1 := by
    have h1c : (1 : ℂ) + (c : ℂ) ≠ 0 := by
      have : (0 : ℝ) < 1 + c := by linarith
      exact_mod_cast this.ne'
    rw [heu, huu]; push_cast; field_simp
  unfold hh
  rw [hco]
  unfold uu
  rw [neg_one_smul]
  abel
end Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.FL
