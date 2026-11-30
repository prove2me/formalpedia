-- Prove2me | Theorems.hex_0a.hex_3e.Thm_UpperTheory_V_Alg_wPres_maximalIdeal_gr_zero_eq_sup_span_monomials
-- name    : UpperTheory.V.Alg.wPres_maximalIdeal_gr_zero_eq_sup_span_monomials
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:11:27.187129+00:00
-- url     : https://prove2.me/theorems/0a3e951b-e2fc-5d00-ab7e-04bb7afbac54
-- title:
--   Alg: w Pres maximal Ideal gr zero eq sup span monomials
-- statement:
--   The Alg construction uses the w Pres maximal Ideal gr zero eq sup span monomials property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/WPresMaximalIdealGrZeroEqSupSpanMonomials.lean#L14-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/WPresMaximalIdealGrZeroEqSupSpanMonomials.lean#L14-L81

import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_1a.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_PartSpan
import Definitions.hex_48.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_WPresMaximalIdealGrZeroEqSupSpanMonomials
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg

theorem UpperTheory.V.Alg.wPres_maximalIdeal_gr_zero_eq_sup_span_monomials :
    ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [DecidableEq X] (R : Type) [CommRing R] [Algebra O R] [IsCO O R] (W : WPres O X R), (∀ s, W.z s ∈ maximalIdeal R) → ∀ [IsCO O (W.gr 0)], (∀ b : W.gr 0, b ∈ maximalIdeal (W.gr 0) ↔ ((b : W.A) : R) ∈ maximalIdeal R) ∧
      ∃ u : Finset (W.gr 0), (∀ b ∈ u, ∃ n : W.σ →₀ ℕ, n ≠ 0 ∧ Finsupp.weight W.wt n = 0 ∧ ((b : W.A) : R) = n.prod fun s k => W.z s ^ k) ∧
        maximalIdeal (W.gr 0) = (maximalIdeal O).map (algebraMap O (W.gr 0)) ⊔ Ideal.span (u : Set (W.gr 0)) := by sorry
