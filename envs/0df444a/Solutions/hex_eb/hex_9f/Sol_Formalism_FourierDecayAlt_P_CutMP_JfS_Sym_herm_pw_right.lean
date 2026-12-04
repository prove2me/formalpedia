-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.herm_pw_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:18:27.451622+00:00
-- url     : https://prove2.me/submissions/d5c5092c-b9cc-4fd3-a9d7-cb7036b8d5fb

import Definitions.hex_22.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FltZeroEq
import Definitions.hex_b3.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymbolLevi
import Theorems.hex_f1.hex_0d.Thm_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_pw_mulVec
import Theorems.hex_67.hex_a3.Thm_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_herm_eq
import Theorems.hex_ca.hex_09.Thm_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_hpk_mulVec_wb
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_61.hex_61.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_hpk_mulVec_wb
import Theorems.hex_5f.hex_af.Thm_NFOne_herm_eq
import Theorems.hex_be.hex_d0.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_GS_herm_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JfS Formalism.FourierDecayAlt.P.CutMP.JfS.Sym
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JfS.Sym
theorem _root_.solution {v : Fin (2 * r + k + 1) → ℂ} (hv : inWb k r v) (x : Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) v (diagonal (pw (k := k) (r := r)) *ᵥ x) = herm (Hpk k r) v x := by
  rw [herm_eq, herm_eq]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hpk_mulVec_wb hv, pw_mulVec, pw]
  split_ifs with h
  · rw [one_mul]
  · rw [hv i (by omega), mul_zero, mul_zero, mul_zero]
end Formalism.FourierDecayAlt.P.CutMP.JfS.Sym
