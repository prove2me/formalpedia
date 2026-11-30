-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_RatioFieldSpan_adjoin_le_5f56b0ca0e21
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:41:48.284911+00:00
-- url     : https://prove2.me/submissions/a5b12bba-5de9-4a70-8230-feaa8081b9a7

import Mathlib
import Definitions.hex_2b.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsRatioFieldSpan
import Definitions.hex_c3.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PRatioFieldSpan
import Theorems.hex_aa.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_RatioFieldSpan_div_mem_adjoin_bbc51ace1970

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.LowerBoundFree.RatioFieldSpan
variable {F M : Type} [Field F] [Field M] [Algebra F M]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.RatioFieldSpan
theorem _root_.solution {I J : Type} (u : I → M) (w : J → M) (v v' : M)
    (hw : ∀ j, w j ∈ Submodule.span F (Set.range u)) (hv' : v' ∈ Submodule.span F (Set.range u))
    (hv : v ≠ 0) (hv'0 : v' ≠ 0) :
    IntermediateField.adjoin F (Set.range fun j => w j / v') ≤
      IntermediateField.adjoin F (Set.range fun i => u i / v) := by
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  have h1 := div_mem_adjoin (F := F) u v (hw j)
  have h2 := div_mem_adjoin (F := F) u v hv'
  have key : w j / v' = (w j / v) / (v' / v) := by
    field_simp
  show w j / v' ∈ IntermediateField.adjoin F (Set.range fun i => u i / v)
  rw [key]
  exact div_mem h1 h2
end GroundTheory.Heights₂.Heights.LowerBoundFree.RatioFieldSpan
