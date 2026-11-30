-- Prove2me | Theorems.hex_0c.hex_4e.Thm_CrystallineSemistableComparison_Adic_IsSys_nsmul_mod
-- name    : CrystallineSemistableComparison.Adic.IsSys.nsmul_mod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:13:50.369311+00:00
-- url     : https://prove2.me/theorems/0c4e61a3-0616-4684-84b4-1c6910932d24
-- title:
--   Is Sys: nsmul mod
-- statement:
--   The Is Sys construction uses the nsmul mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/PowNsmulEqZero.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/PowNsmulEqZero.lean#L53-L56

import Mathlib
import Definitions.hex_24.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PowNsmulEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory
open CrystallineSemistableComparison CrystallineSemistableComparison.Adic
variable {l : ℕ} [Fact l.Prime] {A : ℕ → Type*} [∀ k, AddCommGroup (A k)] [∀ k, Module ℤ_[l] (A k)]
  {ρ : ∀ m n : ℕ, A m →+ A n} {S : Submodule ℤ_[l] (∀ k, A k)}
open CrystallineSemistableComparison.Adic.IsSys
variable (hA : IsSys l A ρ)
include hA

theorem CrystallineSemistableComparison.Adic.IsSys.nsmul_mod {n : ℕ} (a : ℕ) (y : A n) : a • y = (a % l ^ n) • y := by sorry
