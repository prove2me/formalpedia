-- Prove2me | solution 1 for GlobalTheory.SgInf.IsomBound.eucl_fam_mulVec_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:27:03.77416+00:00
-- url     : https://prove2.me/submissions/4dee2685-0050-4bf0-b271-0b2046c8fea4

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_01.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RegularPosCompl
import Definitions.hex_29.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelRegionNormBound
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_4f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsometryOpNormBoundedByTwoFrames
import Theorems.hex_0b.hex_db.Thm_GlobalTheory_SgInf_IsomBound_eucl_smul
import Theorems.hex_07.hex_15.Thm_GlobalTheory_SgInf_IsomBound_eucl_sum_le
import Theorems.hex_00.hex_bf.Thm_GlobalTheory_SgInf_IsomBound_fam_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.IsomBound
open GlobalTheory.SgInf.FrameBound
variable {n : ℕ} {ι : Type} [Fintype ι]
namespace GlobalTheory.SgInf.IsomBound
theorem _root_.solution (b : ι → Fin n → ℂ) (M : ℝ) (hM : ∀ i, eucl (b i) ≤ M) (x : ι → ℂ) :
    eucl (fam b *ᵥ x) ≤ M * ∑ i, ‖x i‖ := by
  rw [fam_mulVec]
  refine (eucl_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [eucl_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM i) (norm_nonneg _)
end GlobalTheory.SgInf.IsomBound
