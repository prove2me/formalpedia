-- Prove2me | Theorems.hex_14.hex_67.Thm_CrystallineSemistableComparison_Adic_cyclic_tors
-- name    : CrystallineSemistableComparison.Adic.cyclic_tors
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:30:34.125334+00:00
-- url     : https://prove2.me/theorems/14672e3a-4ef8-4fbc-a61f-a5da042efda5
-- title:
--   Adic: cyclic tors
-- statement:
--   The Adic construction uses the cyclic tors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/TorsOfForall.lean#L54-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/TorsOfForall.lean#L54-L70

import Mathlib
import Definitions.hex_24.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PowNsmulEqZero
import Definitions.hex_31.hex_2c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_TorsOfForall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.Adic
variable {l : ℕ} [Fact l.Prime]
variable {M : Type*} [AddCommGroup M] [Module ℤ_[l] M]

theorem CrystallineSemistableComparison.Adic.cyclic_tors (g : M) (hg : ∀ x : M, ∃ c : ℤ_[l], x = c • g) :
    ∃ N : ℕ, ∀ t : M, (∃ n : ℕ, (l : ℤ_[l]) ^ n • t = 0) → (l : ℤ_[l]) ^ N • t = 0 := by sorry
