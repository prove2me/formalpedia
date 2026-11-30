-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.nm_v_nonneg_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:38:58.171822+00:00
-- url     : https://prove2.me/submissions/9ee2f733-e7ae-4814-87be-54ba9d7319cd

import Definitions.hex_93.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PrimeCastNeZero
import Definitions.hex_b6.hex_6e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RationalLowerBounds
import Theorems.hex_94.hex_2f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nm_v_nonneg
import Theorems.hex_07.hex_0f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nm_v_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
variable {K : Type*} [Field K] {R : Subring K} {p : ℕ}
variable (R p)
variable {R p}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (h : nm_Hyp R p) {x : K} (hx : x ≠ 0) : 0 ≤ nm_v R p x ↔ x ∈ R :=
  ⟨fun h0 => by
    by_contra hxR
    exact absurd (nm_v_neg h hxR) (not_lt.2 h0), nm_v_nonneg h hx⟩
end Formalism.MainNotions.FormalGroupSystem.Pf
