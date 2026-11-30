-- Prove2me | Theorems.hex_12.hex_42.Thm_CrystallineSemistableComparison_Adic_tmul_eq_zero
-- name    : CrystallineSemistableComparison.Adic.tmul_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:27:25.770262+00:00
-- url     : https://prove2.me/theorems/12426ce5-6c09-5db8-8251-d7edc7932af6
-- title:
--   Adic: tmul eq zero
-- statement:
--   The Adic construction uses the tmul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/TorsOfForall.lean#L85-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/TorsOfForall.lean#L85-L94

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

theorem CrystallineSemistableComparison.Adic.tmul_eq_zero (x : M) : (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] x = 0 ↔ ∃ n : ℕ, (l : ℤ_[l]) ^ n • x = 0 := by sorry
