-- Prove2me | Theorems.hex_2d.hex_30.Thm_CrystallineSemistableComparison_Adic_lsmul_eq
-- name    : CrystallineSemistableComparison.Adic.lsmul_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:30:26.695126+00:00
-- url     : https://prove2.me/theorems/2d30c583-e317-4ee9-ba82-ee4c601ce283
-- title:
--   Adic: lsmul eq
-- statement:
--   The Adic construction uses the lsmul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/TorsOfForall.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/TorsOfForall.lean#L15-L17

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

theorem CrystallineSemistableComparison.Adic.lsmul_eq {N : Type*} [AddCommGroup N] [Module ℤ_[l] N] (n : ℕ) (y : N) :
    (l : ℤ_[l]) ^ n • y = l ^ n • y := by sorry
