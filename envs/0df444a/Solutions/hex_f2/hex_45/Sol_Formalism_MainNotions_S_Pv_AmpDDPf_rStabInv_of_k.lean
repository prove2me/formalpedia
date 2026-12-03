-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.AmpDDPf.rStabInv_of_k
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T07:56:49.443006+00:00
-- url     : https://prove2.me/submissions/16cafd16-78de-42c9-80c6-f660062481fc

import Definitions.hex_65.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpOrbOfAmpDD
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
import Definitions.hex_b5.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_RStabInv
import Theorems.hex_f6.hex_c1.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_bsetting_of
import Theorems.hex_46.hex_62.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_closedR
import Theorems.hex_bf.hex_ec.Thm_Formalism_FourierDecayAlt_P_haar_measure_inversion
import Theorems.hex_49.hex_8e.Thm_Formalism_FourierDecayAlt_P_radial_measure_is_haar
import Theorems.hex_6e.hex_4b.Thm_Formalism_FourierDecayAlt_P_unitary_group_closed
import Theorems.hex_5b.hex_5b.Thm_P2M_Formalism_MainNotions_BridgeLemma__hu_general_6e114c8727dd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf
open Formalism.QuantumDeterminants
namespace Formalism.MainNotions.S.Pv.AmpDDPf
theorem _root_.solution (k r : ℕ) (hk : 1 ≤ k) (L : Formalism.MainNotions.S.LocBessel k r)
    (γ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (μR : Measure (Mt k r))
    (hγ : γ ∈ UH (Hpk k r)) (hmono : Formalism.FourierDecayAlt.C2.IsMonomial (Formalism.QuantumDeterminants.Zhat k r L.z L.z' γ))
    (hμ : Formalism.MainNotions.S.IsHaarOn (Formalism.MainNotions.S.RStab k r γ) μR) :
    μR.map (fun x => fun i j => (Matrix.of x)⁻¹ i j) = μR := by
  obtain ⟨w, d, hd, hZ⟩ := hmono
  obtain ⟨D, hDz, hDz'⟩ := bsetting_of k r hk L.z L.z' L.hz L.hz'
  have hγG : γ ∈ Formalism.FourierDecayAlt.B.GV k r := hγ
  have hunit : IsUnit γ.det := (Formalism.FourierDecayAlt.P.unitary_group_closed k r).unit γ hγG
  have hcl := Formalism.FourierDecayAlt.P.Dx2.OrbJ.closedR (k := k) (r := r) hunit
  have hν := Formalism.FourierDecayAlt.P.radial_measure_is_haar k r ℂ ℂ D γ w d hγG hd (by rw [hDz, hDz']; exact hZ)
  have hμ' : Formalism.FourierDecayAlt.B.IsHaarOn (Formalism.FourierDecayAlt.C6.Rset γ) μR := Formalism.MainNotions.BridgeLemma₃.hu_general hcl hν hμ
  exact Formalism.FourierDecayAlt.P.haar_measure_inversion k r _ μR hcl hμ'
end Formalism.MainNotions.S.Pv.AmpDDPf
