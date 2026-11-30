-- Prove2me | Theorems.hex_0e.hex_c5.Thm_CrystallineSemistableComparison_Adic_IsSys_mem_span_of
-- name    : CrystallineSemistableComparison.Adic.IsSys.mem_span_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:13:58.188197+00:00
-- url     : https://prove2.me/theorems/0ec5c454-6d77-46b1-8578-ff50f9a35bde
-- title:
--   Is Sys: mem span of
-- statement:
--   The Is Sys construction uses the mem span of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/PowNsmulEqZero.lean#L90-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/PowNsmulEqZero.lean#L90-L152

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
variable (hA : IsSys l A ρ) (hS : ∀ x, x ∈ S ↔ ∀ k, ρ (k + 1) k (x (k + 1)) = x k)
include hA hS

theorem CrystallineSemistableComparison.Adic.IsSys.mem_span_of {I : Type*} [Fintype I] (g : I → ∀ k, A k) (hg : ∀ i, g i ∈ S)
    (h1 : ∀ x ∈ S, ∃ n ∈ Submodule.span ℤ_[l] (Set.range g), x 1 = n 1) {x : ∀ k, A k} (hx : x ∈ S) :
    x ∈ Submodule.span ℤ_[l] (Set.range g) := by sorry
