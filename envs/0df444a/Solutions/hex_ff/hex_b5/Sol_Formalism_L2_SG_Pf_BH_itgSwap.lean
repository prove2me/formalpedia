-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BH.itgSwap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:05:55.180361+00:00
-- url     : https://prove2.me/submissions/983eef7c-198d-428a-ac57-a58a5b518dda

import Mathlib
import Definitions.hex_bc.hex_f4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHIter
import Definitions.hex_b9.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstGEB
import Definitions.hex_b9.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstPf
import Definitions.hex_b9.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstGE
import Definitions.hex_34.hex_f0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHGlue
import Theorems.hex_3a.hex_3e.Thm_Formalism_L2_SG_Pf_BH_meas_fA
import Theorems.hex_ac.hex_55.Thm_Formalism_L2_SG_Pf_BH_meas_fB
import Theorems.hex_4a.hex_7c.Thm_Formalism_L2_SG_Pf_BH_meas_fA_slice
import Theorems.hex_b5.hex_32.Thm_Formalism_L2_SG_Pf_BH_meas_fB_slice
import Theorems.hex_47.hex_9a.Thm_Formalism_L2_SG_Pf_BH_fA_inv
import Theorems.hex_bc.hex_b9.Thm_Formalism_FourierDecayAlt_P_B2x1_invM_meas
import Theorems.hex_8f.hex_11.Thm_Formalism_FourierDecayAlt_P_B2x2_invM_meas
import Theorems.hex_ca.hex_41.Thm_Formalism_FourierDecayAlt_P_B2x9_invM_meas
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_ae.hex_c5.Thm_Formalism_FourierDecayAlt_P_B5_haar_sigmaFinite
import Theorems.hex_ea.hex_ee.Thm_Formalism_FourierDecayAlt_P_B6_haar_sigmaFinite
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_f8.hex_51.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_invM_meas
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_b3.hex_dc.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_haar_sigmaFinite
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f8.hex_59.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_invM_meas
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_bf.hex_ec.Thm_Formalism_FourierDecayAlt_P_haar_measure_inversion
import Theorems.hex_df.hex_dc.Thm_Formalism_FourierDecayAlt_P_unipotent_radical_closed
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_f2.hex_d9.Thm_Formalism_L2_SG_Pf_Jac_unit_of_UH
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Jac
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.BH
theorem _root_.solution : ItgSwap := by
  intro k r νN νb hN hb g f hf
  have sN := Formalism.FourierDecayAlt.P.B5.haar_sigmaFinite hN
  have sb := Formalism.FourierDecayAlt.P.B5.haar_sigmaFinite hb
  have hinv : νN.map Formalism.FourierDecayAlt.B2.invM = νN :=
    Formalism.FourierDecayAlt.P.haar_measure_inversion k r (Nset k r) νN (Formalism.FourierDecayAlt.P.unipotent_radical_closed k r) hN
  have hA := hf.comp (meas_fA (k := k) (r := r) g)
  have hB := hf.comp (meas_fB (k := k) (r := r) g)
  have e0 : (fun p : (Mt k r × Mt k r) × Mt k r => f ((Matrix.of p.1.1)⁻¹ * g * Matrix.of p.2 * Matrix.of p.1.2)) =
      fun p => f (fA g p.1.1 p.1.2 p.2) := by funext p; rfl
  rw [e0, lintegral_prod (fun p : (Mt k r × Mt k r) × Mt k r => f (fA g p.1.1 p.1.2 p.2)) hA.aemeasurable]
  rw [lintegral_prod (fun q : Mt k r × Mt k r => ∫⁻ m, f (fA g q.1 q.2 m) ∂νb)
    (hA.lintegral_prod_right' (ν := νb)).aemeasurable]

  have key : ∀ F : Mt k r → ℝ≥0∞, Measurable F → ∫⁻ a, F a ∂νN = ∫⁻ a, F (Formalism.FourierDecayAlt.B2.invM a) ∂νN := by
    intro F hF
    conv_lhs => rw [← hinv]
    exact lintegral_map hF Formalism.FourierDecayAlt.P.B2x1.invM_meas
  have hF : Measurable fun a : Mt k r => ∫⁻ b, ∫⁻ m, f (fA g a b m) ∂νb ∂νN :=
    (hA.lintegral_prod_right' (ν := νb)).lintegral_prod_right' (ν := νN)
  refine (key _ hF).trans ?_
  refine lintegral_congr_ae ?_
  have hae : ∀ᵐ a ∂νN, (Matrix.of a : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) ∈ Nset k r :=
    ae_iff.2 hN.conc
  filter_upwards [hae] with a ha
  have hau : IsUnit (Matrix.of a : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ).det := unit_of_UH ha.1
  have hG : Measurable fun b : Mt k r => ∫⁻ m, f (fA g (Formalism.FourierDecayAlt.B2.invM a) b m) ∂νb := by
    exact (meas_fA_slice g (Formalism.FourierDecayAlt.B2.invM a) hf).lintegral_prod_right'
  refine (key _ hG).trans ?_
  have e1 : ∀ b m : Mt k r, f (fA g (Formalism.FourierDecayAlt.B2.invM a) (Formalism.FourierDecayAlt.B2.invM b) m) = f (fB g a b m) :=
    fun b m => by rw [fA_inv g a b m hau]
  simp_rw [e1]
  refine lintegral_lintegral_swap ?_
  exact (meas_fB_slice g a hf).aemeasurable
end Formalism.L2.SG.Pf.BH
