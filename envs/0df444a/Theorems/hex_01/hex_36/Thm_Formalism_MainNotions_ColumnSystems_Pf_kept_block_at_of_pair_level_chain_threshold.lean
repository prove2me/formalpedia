-- Prove2me | Theorems.hex_01.hex_36.Thm_Formalism_MainNotions_ColumnSystems_Pf_kept_block_at_of_pair_level_chain_threshold
-- name    : Formalism.MainNotions.ColumnSystems.Pf.kept_block_at_of_pair_level_chain_threshold
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:06:41.245129+00:00
-- url     : https://prove2.me/theorems/0136603d-90f9-5fa2-b8f1-e6ba29431667
-- title:
--   Pf: kept block at of pair level chain threshold
-- statement:
--   The Pf construction uses the kept block at of pair level chain threshold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeRatioConsecutive.lean#L258-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeRatioConsecutive.lean#L258-L263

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

theorem Formalism.MainNotions.ColumnSystems.Pf.kept_block_at_of_pair_level_chain_threshold {C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ} (h1 : KeptPairAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc)
    (h2 : KeptLevelAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc) (h3 : KeptChainAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc)
    (h4 : KeptThresholdAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc) : KeptBlockAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc := by sorry
