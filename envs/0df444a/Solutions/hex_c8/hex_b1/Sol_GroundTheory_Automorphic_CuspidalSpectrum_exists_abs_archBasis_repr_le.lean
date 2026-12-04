-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.exists_abs_archBasis_repr_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:48:28.997482+00:00
-- url     : https://prove2.me/submissions/198a7b48-6e93-46e4-b286-dbb82b83ab69

import Mathlib
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_25.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_AltSum
import Definitions.hex_b2.hex_18.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDiff
import Theorems.hex_b6.hex_51.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_abs_le_of_linear
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (Y : ArchMatrix K n) (j : Fin (archDim K n)),
      |(archBasis K n).repr Y j| ≤ c * ‖Y‖ := by
  choose C hC0 hC using fun j => exists_abs_le_of_linear ((archBasis K n).coord j)
  refine ⟨∑ j, C j, Finset.sum_nonneg fun j _ => hC0 j, fun Y j => ?_⟩
  refine (hC j Y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact Finset.single_le_sum (f := C) (fun j _ => hC0 j) (Finset.mem_univ j)
end GroundTheory.Automorphic.CuspidalSpectrum
