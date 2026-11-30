-- Prove2me | Theorems.hex_19.hex_c4.Thm_Formalism_MainNotions_ColumnSystems_Pf_kept_pair_of_three_lines
-- name    : Formalism.MainNotions.ColumnSystems.Pf.kept_pair_of_three_lines
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:06:42.191543+00:00
-- url     : https://prove2.me/theorems/19c4472d-50fb-5ea2-a8bb-1cd6b0e55bc4
-- title:
--   Pf: kept pair of three lines
-- statement:
--   The Pf construction uses the kept pair of three lines property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeRatioConsecutive.lean#L531-L684
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeRatioConsecutive.lean#L531-L684

import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
import Definitions.hex_c8.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeRatioConsecutive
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
open Formalism.MainNotions.G Finset

theorem Formalism.MainNotions.ColumnSystems.Pf.kept_pair_of_three_lines {C0 CYb Cde Ck CD Cb CE1 CE2 Cc H : ℝ}
    (hstd : ∀ X : Loc, D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X → Std C0 Cde CE1 CE2 H X)
    (hU : PairUAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc) (hS : PairSAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc)
    (hX : PairXAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc) : KeptPairAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc := by sorry
