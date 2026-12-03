-- Prove2me | Theorems.hex_05.hex_48.Thm_Formalism_MainNotions_Gaps_LevGap_mem_dualSet_latT
-- name    : Formalism.MainNotions.Gaps.LevGap.mem_dualSet_latT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T07:41:01.020192+00:00
-- url     : https://prove2.me/theorems/0548aabc-c3b8-52bd-abad-a21da58b09a9
-- title:
--   Lev Gap: mem dual Set lat T
-- statement:
--   The Lev Gap construction uses the mem dual Set lat T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapLat.lean#L207-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapLat.lean#L207-L219

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField Formalism.UG Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] {n : Type} [Fintype n] [DecidableEq n]
variable (σ : E →+* E) {i0 : n} {pz : 𝓞 E} {T : ℕ}

theorem Formalism.MainNotions.Gaps.LevGap.mem_dualSet_latT {y : n → E} :
    y ∈ dualSet σ 1 (latT i0 pz) ↔ σ (pz : E) * y i0 ∈ (algebraMap (𝓞 E) E).range ∧
      ∀ i, i ≠ i0 → y i ∈ (algebraMap (𝓞 E) E).range := by sorry
