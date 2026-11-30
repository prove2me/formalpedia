-- Prove2me | solution 1 for PI.FockOneDegW.Swap.rename_omAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:27:37.359688+00:00
-- url     : https://prove2.me/submissions/fb6130bb-ffd5-42ae-ab5b-7c08c8faeece

import Definitions.hex_2f.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockDegreeOne_OneDegOfHalves
import Definitions.hex_81.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockDegreeOne_OmEDiagMonomial
import Definitions.hex_0f.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockDegreeOne_KroneckerOneRightSwap
import Theorems.hex_75.hex_cd.Thm_PI_FockOneDegW_Swap_rename_omE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix FockH1Action MvPolynomial
open PI PI.FockOneDegW PI.FockOneDegW.Swap
open PI.FockOneDegW PI.FockOneDegW.Diag
variable {p q r s : ℕ}
namespace PI.FockOneDegW.Swap
theorem _root_.solution (M : Matrix (Ln p q r s) (Ln p q r s) ℂ) (P : Pol p q r s) :
    rename (sw p q r s) (omAct p q r s M P) =
      omAct r s p q (M.submatrix (sw p q r s).symm (sw p q r s).symm) (rename (sw p q r s) P) := by
  simp only [omAct, LinearMap.sum_apply, LinearMap.smulRight_apply,
    Matrix.entryLinearMap_apply, LinearMap.smul_apply]
  rw [map_sum]
  simp only [map_sum, map_smul, rename_omE]
  refine Fintype.sum_equiv (sw p q r s) _ _ (fun l => ?_)
  refine Fintype.sum_equiv (sw p q r s) _ _ (fun l' => ?_)
  simp [Matrix.submatrix_apply]
end PI.FockOneDegW.Swap
