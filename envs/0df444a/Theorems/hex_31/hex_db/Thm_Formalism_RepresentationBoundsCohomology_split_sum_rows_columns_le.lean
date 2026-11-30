-- Prove2me | Theorems.hex_31.hex_db.Thm_Formalism_RepresentationBoundsCohomology_split_sum_rows_columns_le
-- name    : Formalism.RepresentationBoundsCohomology.split_sum_rows_columns_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:35:52.922685+00:00
-- url     : https://prove2.me/theorems/31db8c91-12bf-47df-a973-77b249a98db1
-- title:
--   Representation Bounds Cohomology: split sum rows columns le
-- statement:
--   The Representation Bounds Cohomology construction uses the split sum rows columns le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/TorsionLengthCounts/TheoremFiveSplitOfBounds.lean#L10-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/TorsionLengthCounts/TheoremFiveSplitOfBounds.lean#L10-L24

import Definitions.hex_4a.hex_bd.Def_Formalism_WachLatticeTwists_StatementSplit
import Definitions.hex_4d.hex_3b.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_CharacterColumnKernelsOfBlockChiCOfBlockChiOne
import Definitions.hex_04.hex_1a.Def_Formalism_WachLatticeTwists_TorsionLengthCounts_TheoremFiveSplitOfBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology

theorem Formalism.RepresentationBoundsCohomology.split_sum_rows_columns_le (v : ℕ∞) (what₂ cols : Finset ℕ) (conj : ℕ → ℕ) (lenRow F G : ℕ → ℕ∞)
    (s R1 R2 R3 R4 R5 R6 : ℕ∞)
    (hk : v ≤ ∑ w ∈ what₂, lenRow w + ∑ w ∈ cols, F w + s + R1 + R2 + R3 + R4 + R5 + R6)
    (hrows : what₂ = cols.image conj) (hF : ∀ w ∈ cols, F w + lenRow (conj w) ≤ G w) :
    v ≤ ∑ w ∈ cols, G w + s + R1 + R2 + R3 + R4 + R5 + R6 := by sorry
