-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CP_chernForm_transition_63ae19d2cbe5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:22:31.543071+00:00
-- url     : https://prove2.me/submissions/bdeb44e7-eddb-4311-85ad-28cd0c3f2eac

import Mathlib
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_4d.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyTransition
import Theorems.hex_c8.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_CP_fsHerm_smul_ff074dabb419
import Theorems.hex_89.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_CP_fsHerm_add_smul_152e82df9bab
import Theorems.hex_82.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_CP_chernForm_eq_fsHerm_cfd2d92688fa
import Theorems.hex_7b.hex_11.Thm_P2M_GroundTheory_Heights__Heights_CP_liftVec_fderiv_transition_c43d7634ed27
import Theorems.hex_a8.hex_54.Thm_P2M_GroundTheory_Heights__Heights_CP_chartVec_transition_96cedf693a23

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open scoped ComplexConjugate Matrix
open Set
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP
namespace GroundTheory.Heights₂.Heights.CP
theorem _root_.solution (i j : Fin (N + 1)) {z : Fin N → ℂ} (hz : chartVec i z j ≠ 0)
    (ξ η : Fin N → ℂ) :
    ∑ a, ∑ b, chernCoeff i z a b * ξ a * conj (η b) =
      ∑ a, ∑ b, chernCoeff j (transition i j z) a b * fderiv ℂ (transition i j) z ξ a *
        conj (fderiv ℂ (transition i j) z η b) := by
  rw [chernForm_eq_fsHerm, chernForm_eq_fsHerm, chartVec_transition i j hz,
    liftVec_fderiv_transition i j hz, liftVec_fderiv_transition i j hz,
    fsHerm_smul (inv_ne_zero hz), fsHerm_add_smul]
end GroundTheory.Heights₂.Heights.CP
