-- Prove2me | Theorems.hex_19.hex_c8.Thm_Formalism_MainNotions_ColumnSystems_Pf_le_finsum_of_nonneg
-- name    : Formalism.MainNotions.ColumnSystems.Pf.le_finsum_of_nonneg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:12:48.923072+00:00
-- url     : https://prove2.me/theorems/19c8e06f-1371-4c1f-8bc6-ccea7aacbd36
-- title:
--   Pf: le finsum of nonneg
-- statement:
--   The Pf construction uses the le finsum of nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/WdimUp.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/WdimUp.lean#L12-L19

import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
import Definitions.hex_a2.hex_7b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WdimUp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function

theorem Formalism.MainNotions.ColumnSystems.Pf.le_finsum_of_nonneg {α : Type*} (f : α → ℚ) (c : ℚ) (hc : 0 < c) (hs : ∑ᶠ x, f x = c) (hnn : ∀ x, 0 ≤ f x) (a : α) :
    f a ≤ c := by sorry
