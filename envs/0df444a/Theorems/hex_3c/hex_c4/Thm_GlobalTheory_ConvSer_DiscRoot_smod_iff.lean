-- Prove2me | Theorems.hex_3c.hex_c4.Thm_GlobalTheory_ConvSer_DiscRoot_smod_iff
-- name    : GlobalTheory.ConvSer.DiscRoot.smod_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:47:24.438581+00:00
-- url     : https://prove2.me/theorems/3cc4b4f2-e6cc-4704-883a-a4828a7ad80b
-- title:
--   Disc Root: smod iff
-- statement:
--   The Disc Root construction uses the smod iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsRootOpenDiscOfWeierstrassDegree.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsRootOpenDiscOfWeierstrassDegree.lean#L40-L44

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

theorem GlobalTheory.ConvSer.DiscRoot.smod_iff (p x y : ball K) (n : ℕ) :
    x ≡ y [SMOD (Ideal.span {p} ^ n • ⊤ : Submodule (ball K) (ball K))] ↔
      ‖(x : K) - y‖ ≤ ‖(p : K)‖ ^ n := by sorry
