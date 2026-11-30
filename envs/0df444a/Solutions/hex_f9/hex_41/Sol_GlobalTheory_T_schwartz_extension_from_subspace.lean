-- Prove2me | solution 1 for GlobalTheory.T.schwartz_extension_from_subspace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:43:35.776623+00:00
-- url     : https://prove2.me/submissions/08425342-1010-4ff0-9c4d-4cc4ba87a047

import Mathlib
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzExtensionFromSubspace
import Mathlib
import Definitions.hex_9b.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzExtensionFromSubspaceStatement
import Theorems.hex_13.hex_80.Thm_GlobalTheory_SchwartzExtend_extend_clm_of_submodule


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (P : Submodule ℝ Y),
    ∃ E : SchwartzMap P ℂ →L[ℂ] SchwartzMap Y ℂ, ∀ (φ : SchwartzMap P ℂ) (p : P), E φ (p : Y) = φ p := by
  first | exact @GlobalTheory.SchwartzExtend.extend_clm_of_submodule | exact GlobalTheory.SchwartzExtend.extend_clm_of_submodule | (intros; apply GlobalTheory.SchwartzExtend.extend_clm_of_submodule <;> assumption)
end _root_.GlobalTheory.T
