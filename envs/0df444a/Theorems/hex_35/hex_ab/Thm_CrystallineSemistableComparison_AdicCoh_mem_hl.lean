-- Prove2me | Theorems.hex_35.hex_ab.Thm_CrystallineSemistableComparison_AdicCoh_mem_hl
-- name    : CrystallineSemistableComparison.AdicCoh.mem_hl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:22:37.574124+00:00
-- url     : https://prove2.me/theorems/35ab882a-f98f-55d4-8157-ac3cbe14baeb
-- title:
--   Adic Coh: mem hl
-- statement:
--   The Adic Coh construction uses the mem hl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/CupCastRight.lean#L73-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/CupCastRight.lean#L73-L74

import Mathlib
import Definitions.hex_15.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtSide
import Definitions.hex_24.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PowNsmulEqZero
import Definitions.hex_b8.hex_ba.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_CupCastRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open CrystallineSemistableComparison CrystallineSemistableComparison.AdicCoh
variable (l : ℕ) [Fact l.Prime]

theorem CrystallineSemistableComparison.AdicCoh.mem_hl {E : Spc} {n i : ℤ} (x : ∀ k, HtL l k E n i) :
    x ∈ HlSub l E n i ↔ ∀ k, red (l ^ (k + 1)) (l ^ k) E n i (x (k + 1)) = x k := by sorry
