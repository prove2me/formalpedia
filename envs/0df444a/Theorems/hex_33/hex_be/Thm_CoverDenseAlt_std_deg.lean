-- Prove2me | Theorems.hex_33.hex_be.Thm_CoverDenseAlt_std_deg
-- name    : CoverDenseAlt.std_deg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:59:37.574586+00:00
-- url     : https://prove2.me/theorems/33be1750-df6e-4478-9bf4-bb0642478959
-- title:
--   Cover Dense Alt: std deg
-- statement:
--   The Cover Dense Alt construction uses the std deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/StandardHermitianBundleSemistable.lean#L179-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/StandardHermitianBundleSemistable.lean#L179-L199

import Definitions.hex_00.hex_eb.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_SpanLeOfMem
import Definitions.hex_af.hex_11.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_StandardHermitianBundleSemistable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Heights₂.Heights NumberField TensorProduct ComplexAt GlobalTheory.CompanionTheory.Ar Matrix
open scoped BigOperators ComplexOrder
open CoverDenseAlt
variable {K : Type} [Field K] [NumberField K]

theorem CoverDenseAlt.std_deg (r : ℕ) : (∀ F, (HermitianBundle.standard K r).degree F ≤ 0) ∧
    (HermitianBundle.standard K r).degree ⊤ = 0 := by sorry
