-- Prove2me | solution 1 for GlobalTheory.SgInf.FrameBound.exists_zhat_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:24:48.009897+00:00
-- url     : https://prove2.me/submissions/bbe21289-7e82-4fa6-85fb-cb144485bcf1

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_9e.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormLowerLe
import Definitions.hex_c6.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsLowerUnitriangularMulUpperTriangular
import Definitions.hex_ac.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeadingMinorInvariant
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_7e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsBisMore
import Definitions.hex_29.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelRegionNormBound
import Theorems.hex_d4.hex_71.Thm_GlobalTheory_SgInf_FrameBound_eucl_mulVec_le
import Theorems.hex_53.hex_99.Thm_GlobalTheory_SgInf_FrameBound_herm_le
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_SgInf_FrameBound_eucl_nonneg
import Theorems.hex_85.hex_33.Thm_GlobalTheory_SgInf_opn_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.LeadingMinorInv
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.FrameBound
variable {k r : ℕ}
namespace GlobalTheory.SgInf.FrameBound
theorem _root_.solution (z z' : Fin (2 * r + k + 1) → ℂ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (x : Mat k r) a b, ‖Zhat k r z z' x a b‖ ≤ c * opn x := by
  refine ⟨max 1 (opn (Hpk k r) * ((∑ b, eucl (fvec k r z' b)) * ∑ a, eucl (fvec k r z a))), le_max_left _ _, ?_⟩
  intro x a b
  have e1 : eucl (fvec k r z' b) ≤ ∑ b, eucl (fvec k r z' b) :=
    Finset.single_le_sum (f := fun b => eucl (fvec k r z' b)) (fun _ _ => eucl_nonneg _) (Finset.mem_univ b)
  have e2 : eucl (fvec k r z a) ≤ ∑ a, eucl (fvec k r z a) :=
    Finset.single_le_sum (f := fun a => eucl (fvec k r z a)) (fun _ _ => eucl_nonneg _) (Finset.mem_univ a)
  calc ‖Zhat k r z z' x a b‖ ≤ opn (Hpk k r) * eucl (x *ᵥ fvec k r z' b) * eucl (fvec k r z a) :=
        herm_le _ _ _
    _ ≤ opn (Hpk k r) * (opn x * eucl (fvec k r z' b)) * eucl (fvec k r z a) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (eucl_mulVec_le _ _) (opn_nonneg _))
          (eucl_nonneg _)
    _ = opn (Hpk k r) * (eucl (fvec k r z' b) * eucl (fvec k r z a)) * opn x := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_of_le_right (mul_le_mul_of_nonneg_left
        (mul_le_mul e1 e2 (eucl_nonneg _) ((eucl_nonneg _).trans e1)) (opn_nonneg _))) (opn_nonneg _)
end GlobalTheory.SgInf.FrameBound
