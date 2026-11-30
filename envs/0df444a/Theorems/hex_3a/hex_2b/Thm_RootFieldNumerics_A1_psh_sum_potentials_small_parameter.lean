-- Prove2me | Theorems.hex_3a.hex_2b.Thm_RootFieldNumerics_A1_psh_sum_potentials_small_parameter
-- name    : RootFieldNumerics.A1.psh_sum_potentials_small_parameter
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:24:58.908924+00:00
-- url     : https://prove2.me/theorems/3a2ba0a1-7ffe-44fb-91d7-3adf015de7d8
-- title:
--   A1: psh sum potentials small parameter
-- statement:
--   The A1 construction uses the psh sum potentials small parameter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/PshSumPotentialsSmallParameter.lean#L48-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/PshSumPotentialsSmallParameter.lean#L48-L125

import Mathlib
import Definitions.hex_4d.hex_34.Def_Development_WeilBound_CoreStatements_FlagImmersions_IsPotentialSumPot
import Definitions.hex_26.hex_24.Def_Development_WeilBound_CoreStatements_FlagImmersions_PshSumPotentialsSmallParameter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.A1
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P Filter Topology GlobalTheory.CompanionTheory.Ar.PB

theorem RootFieldNumerics.A1.psh_sum_potentials_small_parameter : ∀ (e : ℕ) (σ : Type) [Fintype σ] (S : AnSys e σ) (Fl : Set σ) (a' : σ) (c₀ abelian₂ : ℝ), 0 < c₀ → (∀ a ∈ Fl, ∀ t, IsPsh S.A ((S.potT a t).rsmul (-1)) ∧ IsPsh S.A (S.potT a t)) → (∀ t, IsPsh S.A (S.potT a' t + S.Θ.rsmul (-c₀))) → a' ∉ Fl → ∃ s₀ > (0 : ℝ), ∀ s, 0 < s → s ≤ s₀ → Real.exp (-(s ^ 2)⁻¹) ≤ S.t₀ ∧ ∀ c : σ → ℝ, c a' = s → ∑ a, |c a| ≤ abelian₂ → (∀ a ∉ Fl, 0 ≤ c a) → IsPsh S.A (sumPot c (fun a => S.potT a (Real.exp (-(s ^ 2)⁻¹))) + S.Θ.rsmul (-(s * c₀ / 2))) := by sorry
