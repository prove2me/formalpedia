-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_flagFurtherTerm_independent_val_emb_63879de83d04
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:53:39.118263+00:00
-- url     : https://prove2.me/submissions/6d089d6b-d17b-4aa1-890b-eea0f7fa7e5b

import Mathlib
import Definitions.hex_5a.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisFurther
import Definitions.hex_50.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsMoreMore
import Definitions.hex_24.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_FullFlag
import Definitions.hex_8a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPolyPairNum
import Definitions.hex_03.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSymmRelabel
import Definitions.hex_66.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFlagFurtherTermIndep
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_d6.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_rename_divDiff_eq_sum_ea3335a284c6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR.flagFurtherTerm_independent
open plainPairNumber (term rename_divDiff_eq_sum)
namespace GroundTheory.Heights₂.Heights.NumbersDVR.flagFurtherTerm_independent
theorem _root_.solution {N r : ℕ} (s : Fin (N + (r + r))) :
    ((emb N r s : Fin ((N + r) + (N + r))) : ℕ) =
      if (s : ℕ) < N then s + N + r else if (s : ℕ) < N + r then s else s + N := by
  induction s using Fin.addCases with
  | left i =>
    simp only [emb, Fin.append_left, Fin.val_natAdd, Fin.val_castAdd, i.isLt, if_true]
    omega
  | right j =>
    induction j using Fin.addCases with
    | left j =>
      simp only [emb, Fin.append_right, Fin.append_left, Fin.val_natAdd, Fin.val_castAdd]
      rw [if_neg (by omega), if_pos (by omega)]
    | right j =>
      simp only [emb, Fin.append_right, Fin.val_natAdd]
      rw [if_neg (by omega), if_neg (by omega)]
      omega
end GroundTheory.Heights₂.Heights.NumbersDVR.flagFurtherTerm_independent
