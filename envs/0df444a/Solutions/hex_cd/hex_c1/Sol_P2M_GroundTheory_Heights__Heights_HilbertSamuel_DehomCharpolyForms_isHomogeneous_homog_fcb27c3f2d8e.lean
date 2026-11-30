-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_isHomogeneous_homog_fcb27c3f2d8e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:14:54.047615+00:00
-- url     : https://prove2.me/submissions/b5ec03d6-8490-4456-9aa3-32178b02ca9f

import Mathlib
import Definitions.hex_0e.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDehomCharpolyForms
import Definitions.hex_aa.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFormsGeneric
import Definitions.hex_ba.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomCharpolyForms
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_cb.hex_66.Thm_GroundTheory_Arith_Toric_LowerBound_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.DehomCharpolyForms
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.DehomCharpolyForms
theorem _root_.solution {D : ℕ} (k : Fin (D + 1)) (N : ℕ) (G : MvPolynomial (Fin (D + 1)) ℚ) :
    (homog k N G).IsHomogeneous N := by
  refine IsHomogeneous.sum _ _ _ fun e he => ?_
  have he' : e ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
  have := (isHomogeneous_X_pow (R := ℚ) k (N - e)).mul (homogeneousComponent_isHomogeneous e G)
  rwa [Nat.sub_add_cancel he'] at this
end GroundTheory.Heights₂.Heights.HilbertSamuel.DehomCharpolyForms
