-- Prove2me | Theorems.hex_2a.hex_2b.Thm_CrystallineSemistableComparison_AdicCoh_cast_inj
-- name    : CrystallineSemistableComparison.AdicCoh.cast_inj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:22:46.531407+00:00
-- url     : https://prove2.me/theorems/2a2b4e9d-43fc-5453-8804-1dbcecbd1443
-- title:
--   Adic Coh: cast inj
-- statement:
--   The Adic Coh construction uses the cast inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/CupCastRight.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/CupCastRight.lean#L40-L41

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
variable {q : ℕ} {E : Spc}

theorem CrystallineSemistableComparison.AdicCoh.cast_inj {n i n' i' : ℤ} (h1 : n = n') (h2 : i = i') {x y : Ht q E n i} : x.cast h1 h2 = y.cast h1 h2 ↔ x = y := by sorry
