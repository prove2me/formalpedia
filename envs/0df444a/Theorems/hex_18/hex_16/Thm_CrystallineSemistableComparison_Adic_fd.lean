-- Prove2me | Theorems.hex_18.hex_16.Thm_CrystallineSemistableComparison_Adic_fd
-- name    : CrystallineSemistableComparison.Adic.fd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:23:19.4054+00:00
-- url     : https://prove2.me/theorems/18161b3c-6f91-4a46-91d7-ecbf92f47977
-- title:
--   Adic: fd
-- statement:
--   The Adic construction uses the fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/TorsOfForall.lean#L96-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/TorsOfForall.lean#L96-L96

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

theorem CrystallineSemistableComparison.Adic.fd [Module.Finite ℤ_[l] M] : FiniteDimensional ℚ_[l] (ℚ_[l] ⊗[ℤ_[l]] M) := by sorry
