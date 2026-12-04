-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LR.real_nondegenerate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:40:36.050408+00:00
-- url     : https://prove2.me/submissions/28fb76b8-816b-4ccc-b400-0e09108fb7c8

import Definitions.hex_d1.hex_83.Def_Formalism_PieriBlockIdeals_StatementLR
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f1.hex_ff.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightMemWZero
import Theorems.hex_62.hex_4f.Thm_Formalism_CohomologicalDescent_LR_formB_apply
import Theorems.hex_a9.hex_65.Thm_Formalism_CohomologicalDescent_LR_hw_norm_pos
import Theorems.hex_87.hex_bf.Thm_Formalism_GradedWeylDivisibility_fockQPos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
namespace Formalism.CohomologicalDescent.LR
theorem _root_.solution : RealNondeg := by
  intro p q w lam2 v hv
  have h := hv v
  rw [formB_apply, div_eq_zero_iff] at h
  rcases h with h | h
  · by_contra hne
    have hne' : (v : MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ) ≠ 0 := fun h0 => hne (Subtype.ext h0)
    exact absurd h (ne_of_gt ((fockQPos _ (v : MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ) v).2 hne'))
  · exact absurd h (ne_of_gt (hw_norm_pos _))
end Formalism.CohomologicalDescent.LR
