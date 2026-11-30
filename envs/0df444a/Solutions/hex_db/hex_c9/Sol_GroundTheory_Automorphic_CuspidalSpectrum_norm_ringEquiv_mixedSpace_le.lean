-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.norm_ringEquiv_mixedSpace_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T22:04:08.559942+00:00
-- url     : https://prove2.me/submissions/20518e3e-acf6-4005-9f20-a574f7825970

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Theorems.hex_fb.hex_e8.Thm_GroundTheory_Automorphic_CuspidalSpectrum_normAtPlace_ringEquiv_mixedSpace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Set Filter Topology Matrix
open scoped NumberField.AdeleRing Classical
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {z : InfiniteAdeleRing K} {c : ℝ} (h : ∀ w, ‖z w‖ ≤ c) :
    ‖InfiniteAdeleRing.ringEquiv_mixedSpace K z‖ ≤ c := by
  classical
  rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
  refine Finset.sup'_le _ _ fun w _ => ?_
  rw [normAtPlace_ringEquiv_mixedSpace]
  exact h w
end GroundTheory.Automorphic.CuspidalSpectrum
