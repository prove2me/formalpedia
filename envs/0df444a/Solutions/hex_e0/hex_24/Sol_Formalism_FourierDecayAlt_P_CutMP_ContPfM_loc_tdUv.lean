-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.ContPfM.loc_tdUv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:58:21.840418+00:00
-- url     : https://prove2.me/submissions/674e619c-4fc5-4b95-8cd7-8d0b9c7200d8

import Definitions.hex_02.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMCont
import Definitions.hex_c9.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPContPf
import Definitions.hex_10.hex_78.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMContPf
import Theorems.hex_2e.hex_b4.Thm_Formalism_FourierDecayAlt_P_CutMP_ContPfM_loc_pbOp
import Theorems.hex_ec.hex_e8.Thm_Formalism_FourierDecayAlt_P_CutMP_ContPfM_loc_cbOp
import Theorems.hex_0a.hex_f4.Thm_Formalism_FourierDecayAlt_P_CutMP_ContPfM_loc_cbiOp
import Theorems.hex_1e.hex_5d.Thm_Formalism_FourierDecayAlt_P_CutMP_ContPf_loc_comp
import Theorems.hex_c2.hex_f4.Thm_Formalism_FourierDecayAlt_P_CutMP_ContPf_loc_id
import Theorems.hex_e4.hex_8b.Thm_Formalism_FourierDecayAlt_P_CutMP_ContPf_loc_smul
import Theorems.hex_b4.hex_e1.Thm_Formalism_FourierDecayAlt_P_CutMP_ContPf_loc_sub
import Theorems.hex_9e.hex_8a.Thm_Formalism_FourierDecayAlt_P_CutMP_ContPf_loc_zero
import Theorems.hex_35.hex_9a.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_loc_zero
import Theorems.hex_3a.hex_5e.Thm_Formalism_FourierDecayAlt_Q_EabGlW_loc_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.ContPfM
open ContPf
variable {r : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
namespace Formalism.FourierDecayAlt.P.CutMP.ContPfM
theorem _root_.solution (Y : ℂ) (b : Fin 2) : ∀ m, Loc (tdUv (X := X) r Y m b)
  | 0 => by
    unfold tdUv
    split_ifs
    · exact loc_id
    · exact loc_zero
  | 1 => by
    unfold tdUv
    split_ifs
    · exact loc_sub (loc_smul Y loc_id) (loc_pbOp _)
    · exact loc_cbiOp _
    · exact loc_zero
  | m + 2 => by
    have ih1 := solution Y b (m + 1)
    have ih0 := solution Y b m
    unfold tdUv
    split_ifs
    · exact loc_sub (loc_sub (loc_smul Y ih1) (loc_comp (loc_pbOp _) ih1))
        (loc_comp (loc_cbOp _) (loc_comp (loc_cbiOp _) ih0))
    · exact loc_zero
end Formalism.FourierDecayAlt.P.CutMP.ContPfM
