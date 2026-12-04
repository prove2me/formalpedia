-- Prove2me | Theorems.hex_35.hex_36.Thm_Formalism_MainNotions_Gaps_LevGap_latT_index
-- name    : Formalism.MainNotions.Gaps.LevGap.latT_index
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T07:41:00.364419+00:00
-- url     : https://prove2.me/theorems/35369763-e0ff-59a4-91bb-b4ca3c0e1f05
-- title:
--   Lev Gap: lat T index
-- statement:
--   The Lev Gap construction uses the lat T index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapLat.lean#L253-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapLat.lean#L253-L278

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

theorem Formalism.MainNotions.Gaps.LevGap.latT_index (hT : T ≠ 0) (hpz : (pz : E) * σ (pz : E) = (T : E)) :
    (latT i0 pz).toAddSubgroup.relIndex
      (Submodule.span (𝓞 E) (dualSet σ 1 (latT i0 pz))).toAddSubgroup =
        T ^ Module.finrank ℚ E := by sorry
