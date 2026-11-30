-- Prove2me | Theorems.hex_32.hex_4f.Thm_Formalism_MainNotions_SelectionLemmas_Pf_mem_colRange_of_le_entry
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.mem_colRange_of_le_entry
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:32:10.842052+00:00
-- url     : https://prove2.me/theorems/324fda79-72c4-50c0-b878-386e09c2f498
-- title:
--   Pf: mem col Range of le entry
-- statement:
--   The Pf construction uses the mem col Range of le entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/MemColRangeOfLeEntry.lean#L172-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/MemColRangeOfLeEntry.lean#L172-L181

import Definitions.hex_e6.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_KillKcolTau
import Definitions.hex_b7.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_MemColRangeOfLeEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {R : Type} [CommRing R] {N r : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.mem_colRange_of_le_entry (μ : Fin (N + 1) → Fin r → ℤ) (i : Fin (N + 1)) (m : Fin r) {c : ℤ} (h1 : 0 ≤ c)
    (h2 : c ≤ μ i m) : c ∈ colRange μ := by sorry
