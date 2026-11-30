-- Prove2me | Theorems.hex_10.hex_95.Thm_GlobalTheory_ConvSer_DiscRoot_root_small
-- name    : GlobalTheory.ConvSer.DiscRoot.root_small
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:47:40.267392+00:00
-- url     : https://prove2.me/theorems/10953130-72ef-4b66-bd98-56cfa8c0d178
-- title:
--   Disc Root: root small
-- statement:
--   The Disc Root construction uses the root small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsRootOpenDiscOfWeierstrassDegree.lean#L146-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsRootOpenDiscOfWeierstrassDegree.lean#L146-L167

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_15.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesIntegralBoundedClosureStatement
import Definitions.hex_6f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowerSeriesEvalTsumUnitDiscPropertiesStatement
import Definitions.hex_ac.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRootOpenDiscOfWeierstrassDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer
open GlobalTheory GlobalTheory.ConvSer GlobalTheory.ConvSer.DiscRoot
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.ConvSer.DiscRoot.root_small [IsAlgClosed K] (r : Polynomial K) (d : ℕ) (hd : 0 < d) (hr : r.degree < d)
    (hc : ∀ n, ‖r.coeff n‖ < 1) : ∃ x : K, ‖x‖ < 1 ∧ (Polynomial.X ^ d - r).eval x = 0 := by sorry
