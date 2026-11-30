-- Prove2me | Theorems.hex_42.hex_45.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_prodFrom_succ
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.T.prodFrom_succ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:42:34.781606+00:00
-- url     : https://prove2.me/theorems/424539d6-98eb-5d4b-b9ba-299f26ade65f
-- title:
--   T: prod From succ
-- statement:
--   The T construction uses the prod From succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ProdFromSelfEqOne.lean#L14-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ProdFromSelfEqOne.lean#L14-L31

import Definitions.hex_07.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DomOfStripDown
import Definitions.hex_48.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ProdFromSelfEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.T
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {N r K : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.T.prodFrom_succ (n0 : ℕ) (B : Fin N → ℕ) (s : ℕ) (hs : s < N) (hsn : s < n0) :
    prodFrom r K n0 B s = Nat.choose (B ⟨s, hs⟩ + (r + K) - 1) (r + K - 1) * prodFrom r K n0 B (s + 1) := by sorry
