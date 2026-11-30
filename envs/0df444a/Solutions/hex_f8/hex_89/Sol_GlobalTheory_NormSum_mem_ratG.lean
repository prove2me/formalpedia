-- Prove2me | solution 1 for GlobalTheory.NormSum.mem_ratG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:22:35.306715+00:00
-- url     : https://prove2.me/submissions/e8533c30-2303-422f-ac6d-198879318ca0

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Theorems.hex_f9.hex_85.Thm_GlobalTheory_NormSum_ratG_eq_ratPts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open GlobalTheory GlobalTheory.NormSum
namespace GlobalTheory.NormSum
theorem _root_.solution {D : D7} {N : ℕ} (g : GA D N) : g ∈ ratG D N ↔ ∃ γ, IsRat D (g : GL (Fin N) (AE D)) γ := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  rw [ratG_eq_ratPts] at h
  obtain ⟨u, -, hu⟩ := h
  exact ⟨(u : Matrix (Fin N) (Fin N) D.host.E), (congrArg Units.val hu).symm⟩
end GlobalTheory.NormSum
