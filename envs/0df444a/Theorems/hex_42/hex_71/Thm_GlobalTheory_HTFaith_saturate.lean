-- Prove2me | Theorems.hex_42.hex_71.Thm_GlobalTheory_HTFaith_saturate
-- name    : GlobalTheory.HTFaith.saturate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:37:59.017324+00:00
-- url     : https://prove2.me/theorems/4271a63c-f23d-5218-b87c-9aea46ca529d
-- title:
--   HTFaith: saturate
-- statement:
--   The HTFaith construction uses the saturate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorOrderFaithfulLattice.lean#L58-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorOrderFaithfulLattice.lean#L58-L89

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_cb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorOrderFaithfulLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
open scoped TensorProduct
open GlobalTheory GlobalTheory.HTFaith

theorem GlobalTheory.HTFaith.saturate (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (x : M) (hx : x ≠ 0) :
    ∃ k : ℕ, ∃ x' : M, x = ((p : ℤ) ^ k) • x' ∧ ¬ ∃ u : M, x' = (p : ℤ) • u := by sorry
