-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LevelPointCoordinates.hpart1_single_es
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:49:59.268051+00:00
-- url     : https://prove2.me/submissions/d95b60a8-f306-474b-9fc7-b1ac7827bd75

import Definitions.hex_6c.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftRuleLevelPoint
import Definitions.hex_14.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHL2
import Definitions.hex_24.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Hpart1SingleEs
import Theorems.hex_0a.hex_c3.Thm_Formalism_FourierDecayAlt_P_B4_hpk_inv
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_3a.hex_4a.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_single_mul_hpk_esI
import Theorems.hex_19.hex_9c.Thm_Formalism_FourierDecayAlt_P_Qx2_hpk_inv
import Theorems.hex_e8.hex_9f.Thm_Formalism_FourierDecayAlt_P_Qx3_hpk_inv
import Theorems.hex_9d.hex_cb.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_hpk_mul_single_esI
import Theorems.hex_93.hex_68.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_single_conjT
import Theorems.hex_ae.hex_fe.Thm_Formalism_FourierDecayAlt_Q_EabLie_hpk_inv
import Theorems.hex_d3.hex_94.Thm_Formalism_FourierDecayAlt_Q_QRR_hpk_inv
import Theorems.hex_45.hex_d3.Thm_Formalism_FourierDecayAlt_Q_TInvW_hpk_inv
import Theorems.hex_5e.hex_35.Thm_Formalism_FourierDecayAlt_Q_TPresLie_hpk_inv
import Theorems.hex_d6.hex_00.Thm_PIQnLT_hpk_inv
import Theorems.hex_f9.hex_b2.Thm_PI_QnHermHaar_HermitianAdjointLemmas_hpk_inv
import Theorems.hex_64.hex_18.Thm_PI_QnRT_hpk_inv
import Theorems.hex_ca.hex_34.Thm_PI_QuotSetU_UnitaryGroupMassFormula_hpk_inv
import Theorems.hex_bd.hex_7e.Thm_QmCapCommW_hpk_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k r j : ℕ}
namespace Formalism.FourierDecayAlt.P.LevelPointCoordinates
theorem _root_.solution (hj : j + 1 ≤ r) (b : Fin j) :
    hpart1 (Hpk k r) (Matrix.single (esI k r ⟨b, by omega⟩) (esI k r ⟨j, by omega⟩) (1 : ℂ)) =
      hM k r j hj (Fin.last j) b.castSucc (-1 / 2) := by
  unfold hpart1 hM
  rw [Formalism.FourierDecayAlt.P.Qx2.hpk_inv, SingleEntryHermitianProducts.single_conjT, star_one, SingleEntryHermitianProducts.hpk_mul_single_esI, single_mul_hpk_esI]
  have h2 : star (-1 / 2 : ℂ) = -1 / 2 := by
    rw [star_div₀, star_neg, star_one, star_ofNat]
  rw [h2, show (-1 / 2 : ℂ) = -(1 / 2) by ring, neg_smul, neg_smul, sub_neg_eq_add, smul_sub]
  change (1 / 2 : ℂ) • Matrix.single (esI k r ⟨b, by omega⟩) (esI k r ⟨j, by omega⟩) (1 : ℂ) -
      (1 / 2 : ℂ) • Matrix.single (eI k r ⟨j, by omega⟩) (eI k r ⟨b, by omega⟩) (1 : ℂ) =
    -((1 / 2 : ℂ) • Matrix.single (eI k r ⟨j, by omega⟩) (eI k r ⟨b, by omega⟩) (1 : ℂ)) +
      (1 / 2 : ℂ) • Matrix.single (esI k r ⟨b, by omega⟩) (esI k r ⟨j, by omega⟩) (1 : ℂ)
  abel
end Formalism.FourierDecayAlt.P.LevelPointCoordinates
